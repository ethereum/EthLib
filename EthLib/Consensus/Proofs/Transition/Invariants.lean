module

public import EthLib.Consensus.Proofs.Transition.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.EpochJustification
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.ParentPayload
public import EthLib.Consensus.Proofs.Transition.Payload
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.SyncAggregate

/-!
# Proofs: invariants of the state transition

A valid block keeps eleven properties of a state, at every fork.

* The registry and the balances keep one entry for each validator.
* Each validator may withdraw no earlier than it exits.
* The finalized, previous justified and current justified epochs stay in increasing order.
* The current justified epoch is at most the previous epoch.
* Each effective balance of the registry is a whole number of increments.
* From Capella, the next sweep of withdrawals starts inside the registry, or at zero.
* From Gloas, the next sweep of builders starts inside the registry of builders, or at zero.
* From Electra, each queued partial withdrawal names a validator of the registry.
* Each position of the registry fits a 64-bit validator index.
* Each validator holds what the layout of the fork gives back.
* From Gloas, each builder holds what the layout of the fork gives back.

The fourth one means the next epoch transition cannot lower the finalized epoch.

The finalized epoch then never decreases.

The fifth one needs the largest effective balances of the preset to be whole numbers of increments.

Most steps form a frame.

A frame keeps the slot and the checkpoints, and it never shrinks the registry of validators.

A block fails when one of its attester slashings fails at the state that the steps before it reach.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork}

/-- Each validator may withdraw no earlier than it exits. -/
def ExitsOrdered (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data, validator.exitEpoch ≤ validator.withdrawableEpoch

/-- Each validator holds zero in the fields that the layout of the fork omits.

Before PQ these are the leanXMSS key and the VRF root, and from PQ the BLS key. -/
def KeysOfFork (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data, validator.KeysAt fork

/-- From Capella, the next sweep of withdrawals starts at a validator of the registry, or at zero.

An empty registry leaves only zero. -/
def SweepStartInside (state : BeaconState preset fork) : Prop :=
  ∀ capella : .shapella ≤ fork,
    (state.nextWithdrawalValidatorIndex capella).toNat < state.validators.data.size ∨
      state.nextWithdrawalValidatorIndex capella = 0

/-- With a validator in the registry, the next sweep of withdrawals starts at one of them. -/
theorem SweepStartInside.lt (holds : SweepStartInside state) (capella : .shapella ≤ fork)
    (nonempty : 0 < state.validators.data.size) :
    (state.nextWithdrawalValidatorIndex capella).toNat < state.validators.data.size := by
  rcases holds capella with inside | zero
  · exact inside
  · rw [zero]
    exact nonempty

/-- A step that keeps the start of the sweep, and never shrinks the registry, keeps it inside. -/
theorem SweepStartInside.of_kept (grows : state.validators.data.size ≤ after.validators.data.size)
    (start : after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex)
    (holds : SweepStartInside state) : SweepStartInside after := by
  intro capella
  rw [start]
  exact (holds capella).imp (fun inside => Nat.lt_of_lt_of_le inside grows) id

/-- From Gloas, the next sweep of builders starts at a builder of the registry, or at zero.

An empty registry of builders leaves only zero. -/
def BuilderSweepStartInside (state : BeaconState preset fork) : Prop :=
  ∀ gloas : .glamsterdam ≤ fork,
    (state.nextWithdrawalBuilderIndex gloas).toNat < (state.builders gloas).data.size ∨
      state.nextWithdrawalBuilderIndex gloas = 0

/-- With a builder in the registry, the next sweep of builders starts at one of them. -/
theorem BuilderSweepStartInside.lt (holds : BuilderSweepStartInside state)
    (gloas : .glamsterdam ≤ fork) (nonempty : 0 < (state.builders gloas).data.size) :
    (state.nextWithdrawalBuilderIndex gloas).toNat < (state.builders gloas).data.size := by
  rcases holds gloas with inside | zero
  · exact inside
  · rw [zero]
    exact nonempty

/-- A step that keeps the start of the sweep of builders keeps it inside their registry.

The step must never shrink the registry of builders. -/
theorem BuilderSweepStartInside.of_kept
    (grows : ∀ gloas : .glamsterdam ≤ fork,
      (state.builders gloas).data.size ≤ (after.builders gloas).data.size)
    (start : after.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex)
    (holds : BuilderSweepStartInside state) : BuilderSweepStartInside after := by
  intro gloas
  rw [start]
  exact (holds gloas).imp (fun inside => Nat.lt_of_lt_of_le inside (grows gloas)) id

/-- From Electra, each queued partial withdrawal names a validator of the registry. -/
def PartialWithdrawalsInside (state : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ entry ∈ (state.pendingPartialWithdrawals electra).data,
    entry.validatorIndex.toNat < state.validators.data.size

/-- A step that keeps the queue of partial withdrawals keeps each entry inside the registry.

The step must never shrink the registry. -/
theorem PartialWithdrawalsInside.of_kept
    (grows : state.validators.data.size ≤ after.validators.data.size)
    (queue : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals)
    (holds : PartialWithdrawalsInside state) : PartialWithdrawalsInside after := by
  intro electra entry member
  rw [queue] at member
  exact Nat.lt_of_lt_of_le (holds electra entry member) grows

/-- A step that keeps the slot, the three checkpoints and the justification bits.

It also keeps the genesis time, the fork versions and the genesis validators root.

Justification and finalization change the checkpoints, so they are not frames.

The slot step moves the epoch on, so it is not one either. -/
structure Frame (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  finalized : after.finalizedCheckpoint = state.finalizedCheckpoint
  previousJustified : after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint
  currentJustified : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint
  justificationBits : after.justificationBits = state.justificationBits
  genesisTime : after.genesisTime = state.genesisTime
  forkVersions : after.forkVersions = state.forkVersions
  genesisValidatorsRoot : after.genesisValidatorsRoot = state.genesisValidatorsRoot
  -- The registry never shrinks.
  registryGrows : state.validators.data.size ≤ after.validators.data.size
  -- The public keys of the validators before it are a prefix of the public keys after it.
  pubkeysPrefix : validatorKeys state <+: validatorKeys after
  -- When no two validators share a key before it, none share a key after it.
  pubkeysDistinct : PubkeysDistinct state → PubkeysDistinct after
  -- A validator that is slashed before it is still slashed after it, at the same position.
  slashed : ∀ (position : Nat) (old validator : Validator),
    state.validators.data[position]? = some old →
    after.validators.data[position]? = some validator →
    old.slashed = true → validator.slashed = true
  -- When each validator has one balance before it, each has one after it.
  balancesMatch : BalancesMatch state → BalancesMatch after
  -- It also keeps each exit no later than its withdrawal.
  exitsOrdered : ExitsOrdered state → ExitsOrdered after
  -- Let the largest effective balances of the preset be whole numbers of increments.
  --
  -- When each effective balance is a whole number of increments before it, the same holds after it.
  aligned : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state →
    EffectiveBalancesAligned after
  -- When the next sweep of withdrawals starts inside the registry before it, it does after it.
  sweepStartInside : SweepStartInside state → SweepStartInside after
  -- So does the next sweep of builders, inside the registry of builders.
  builderSweepStartInside : BuilderSweepStartInside state → BuilderSweepStartInside after
  -- When each queued partial withdrawal names a validator before it, each does after it.
  partialWithdrawalsInside : PartialWithdrawalsInside state → PartialWithdrawalsInside after
  -- When each position of the registry fits a 64-bit index before it, each does after it.
  registryIndexable : state.RegistryIndexable → after.RegistryIndexable
  -- When each validator holds what its layout gives back in the omitted fields, each does after it.
  keysOfFork : KeysOfFork state → KeysOfFork after
  -- So does each builder.
  builderKeysOfFork : BuilderKeysOfFork state → BuilderKeysOfFork after
  -- From Heze, when the PQ registrations hold distinct keys and owners before it, they do after it.
  pqRegistrationsDistinct : ∀ heze,
    PqRegistrationsDistinct state heze → PqRegistrationsDistinct after heze

theorem Frame.refl (state : BeaconState preset fork) : Frame state state :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, List.prefix_refl _, id,
    fun _ _ _ old found => by cases old.symm.trans found; exact id, id, id,
    fun _ => id, id, id, id, id, id, id, fun _ => id⟩

/-- A frame keeps the current and the previous epoch, since it keeps the slot. -/
theorem Frame.epochs {state after : BeaconState preset fork}
    -- A frame relates `state` to `after`.
    (frame : Frame state after) :
    -- The current and the previous epoch of `after` are those of `state`.
    getCurrentEpoch after = getCurrentEpoch state ∧
      getPreviousEpoch after = getPreviousEpoch state := by
  have current : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  exact ⟨current, by unfold getPreviousEpoch; rw [current]⟩

theorem Frame.trans {first second third : BeaconState preset fork} (one : Frame first second)
    (two : Frame second third) : Frame first third := by
  refine ⟨two.slot.trans one.slot, two.finalized.trans one.finalized,
    two.previousJustified.trans one.previousJustified,
    two.currentJustified.trans one.currentJustified,
    two.justificationBits.trans one.justificationBits, two.genesisTime.trans one.genesisTime,
    two.forkVersions.trans one.forkVersions,
    two.genesisValidatorsRoot.trans one.genesisValidatorsRoot,
    Nat.le_trans one.registryGrows two.registryGrows,
    one.pubkeysPrefix.trans two.pubkeysPrefix, two.pubkeysDistinct ∘ one.pubkeysDistinct, ?_,
    two.balancesMatch ∘ one.balancesMatch, two.exitsOrdered ∘ one.exitsOrdered,
    fun maxAligned => two.aligned maxAligned ∘ one.aligned maxAligned,
    two.sweepStartInside ∘ one.sweepStartInside,
    two.builderSweepStartInside ∘ one.builderSweepStartInside,
    two.partialWithdrawalsInside ∘ one.partialWithdrawalsInside,
    two.registryIndexable ∘ one.registryIndexable,
    two.keysOfFork ∘ one.keysOfFork, two.builderKeysOfFork ∘ one.builderKeysOfFork,
    fun heze => two.pqRegistrationsDistinct heze ∘ one.pqRegistrationsDistinct heze⟩
  -- The registry never shrinks, so a position before both steps is a position between them.
  intro position old validator before after slashed
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  have middle : position < second.validators.data.size :=
    Nat.lt_of_lt_of_le inside one.registryGrows
  exact two.slashed position _ validator (Array.getElem?_eq_getElem middle) after
    (one.slashed position old _ before (Array.getElem?_eq_getElem middle) slashed)

/-- A step that keeps the registry and the fields of a frame forms a frame. -/
theorem Frame.of_registry
    -- The registry and the balances keep their sizes.
    (sizes : SameSizes state after)
    -- The start of the next sweep of withdrawals stays inside the registry.
    (sweepStartInside : SweepStartInside state → SweepStartInside after)
    -- The start of the next sweep of builders stays inside their registry.
    (builderSweepStartInside : BuilderSweepStartInside state → BuilderSweepStartInside after)
    -- Each queued partial withdrawal still names a validator.
    (partialWithdrawalsInside :
      PartialWithdrawalsInside state → PartialWithdrawalsInside after)
    (builderKeysOfFork : BuilderKeysOfFork state → BuilderKeysOfFork after)
    -- The registry stays.
    (validators : after.validators = state.validators := by rfl)
    -- The slot stays.
    (slot : after.slot = state.slot := by rfl)
    -- The finalized checkpoint stays.
    (finalized : after.finalizedCheckpoint = state.finalizedCheckpoint := by rfl)
    -- The previous justified checkpoint stays.
    (previousJustified : after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint :=
      by rfl)
    -- The current justified checkpoint stays.
    (currentJustified : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint :=
      by rfl)
    -- The justification bits stay.
    (justificationBits : after.justificationBits = state.justificationBits := by rfl)
    -- The genesis time stays.
    (genesisTime : after.genesisTime = state.genesisTime := by rfl)
    -- The fork versions stay.
    (forkVersions : after.forkVersions = state.forkVersions := by rfl)
    -- The genesis validators root stays.
    (genesisValidatorsRoot : after.genesisValidatorsRoot = state.genesisValidatorsRoot := by rfl)
    (pqRegistrations : ∀ heze,
      PqRegistrationsDistinct state heze → PqRegistrationsDistinct after heze := by
        intro _ held; exact held) :
    -- The step forms a frame.
    Frame state after :=
  ⟨slot, finalized, previousJustified, currentJustified, justificationBits, genesisTime,
    forkVersions, genesisValidatorsRoot, by rw [validators]; exact Nat.le_refl _,
    by rw [validatorKeys, validatorKeys, validators]; exact List.prefix_refl _,
    by unfold PubkeysDistinct validatorKeys; rw [validators]; exact id,
    fun _ _ _ old found => by rw [validators, old] at found; cases found; exact id,
    balancesMatch_of_sameSizes sizes,
    fun ordered => by rw [ExitsOrdered, validators]; exact ordered,
    fun _ holds => by rw [EffectiveBalancesAligned, validators]; exact holds, sweepStartInside,
    builderSweepStartInside, partialWithdrawalsInside,
    fun indexable => by unfold BeaconState.RegistryIndexable; rw [validators]; exact indexable,
    fun keys => by unfold KeysOfFork; rw [validators]; exact keys, builderKeysOfFork,
    pqRegistrations⟩

/-- A step that keeps the slot, the checkpoints, the registry and other fields forms a frame. -/
theorem Frame.of_validators
    -- The registry and the balances keep their sizes.
    (sizes : SameSizes state after)
    -- The registry stays.
    (validators : after.validators = state.validators := by rfl)
    -- The slot stays.
    (slot : after.slot = state.slot := by rfl)
    -- The finalized checkpoint stays.
    (finalized : after.finalizedCheckpoint = state.finalizedCheckpoint := by rfl)
    -- The previous justified checkpoint stays.
    (previousJustified : after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint :=
      by rfl)
    -- The current justified checkpoint stays.
    (currentJustified : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint :=
      by rfl)
    -- The justification bits stay.
    (justificationBits : after.justificationBits = state.justificationBits := by rfl)
    -- The genesis time stays.
    (genesisTime : after.genesisTime = state.genesisTime := by rfl)
    -- The fork versions stay.
    (forkVersions : after.forkVersions = state.forkVersions := by rfl)
    -- The genesis validators root stays.
    (genesisValidatorsRoot : after.genesisValidatorsRoot = state.genesisValidatorsRoot := by rfl)
    -- The start of the sweep of withdrawals stays.
    (sweepStart : after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex :=
      by rfl)
    -- The registry of builders stays.
    (builders : after.builders = state.builders := by rfl)
    -- The start of the sweep of builders stays.
    (builderSweepStart : after.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex :=
      by rfl)
    -- The queue of partial withdrawals stays.
    (partialWithdrawals :
      after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by rfl)
    (pqRegistrations : ∀ heze,
      PqRegistrationsDistinct state heze → PqRegistrationsDistinct after heze := by
        intro _ held; exact held) :
    -- The step forms a frame.
    Frame state after :=
  Frame.of_registry sizes (.of_kept (Nat.le_of_eq (by rw [validators])) sweepStart)
    (.of_kept (fun _ => Nat.le_of_eq (by rw [builders])) builderSweepStart)
    (.of_kept (Nat.le_of_eq (by rw [validators])) partialWithdrawals)
    (fun keys => by unfold BuilderKeysOfFork; rw [builders]; exact keys) validators
    slot finalized previousJustified currentJustified justificationBits genesisTime forkVersions
    genesisValidatorsRoot pqRegistrations

/-- A fold whose every step is a frame is a frame. -/
theorem Frame.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (frame : ∀ s x s', step s x = .ok s' → Frame s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Frame state after :=
  foldlM_ok_invariant (Frame state) (fun _ _ _ before ok => before.trans (frame _ _ _ ok))
    (Frame.refl state) computed

/-- A frame that also keeps the buffer of block roots and the latest block header.

From Gloas it also keeps the latest block hash and the latest bid.

The steps of an epoch after justification form such a frame. -/
structure EpochFrame (state after : BeaconState preset fork) : Prop extends Frame state after where
  blockRoots : after.blockRoots = state.blockRoots
  latestBlockHeader : after.latestBlockHeader = state.latestBlockHeader
  latestBlockHash : after.latestBlockHash = state.latestBlockHash
  latestExecutionPayloadBid : after.latestExecutionPayloadBid = state.latestExecutionPayloadBid

theorem EpochFrame.refl (state : BeaconState preset fork) : EpochFrame state state :=
  ⟨Frame.refl state, rfl, rfl, rfl, rfl⟩

theorem EpochFrame.trans {first second third : BeaconState preset fork}
    (one : EpochFrame first second) (two : EpochFrame second third) : EpochFrame first third :=
  ⟨one.toFrame.trans two.toFrame, two.blockRoots.trans one.blockRoots,
    two.latestBlockHeader.trans one.latestBlockHeader,
    two.latestBlockHash.trans one.latestBlockHash,
    two.latestExecutionPayloadBid.trans one.latestExecutionPayloadBid⟩

/-- A step that keeps the registry, the number of balances and the fields of an epoch frame. -/
theorem EpochFrame.of_validators
    -- The registry and the balances keep their sizes.
    (sizes : SameSizes state after)
    -- The registry stays.
    (validators : after.validators = state.validators := by rfl)
    -- The slot stays.
    (slot : after.slot = state.slot := by rfl)
    -- The finalized checkpoint stays.
    (finalized : after.finalizedCheckpoint = state.finalizedCheckpoint := by rfl)
    -- The previous justified checkpoint stays.
    (previousJustified : after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint :=
      by rfl)
    -- The current justified checkpoint stays.
    (currentJustified : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint :=
      by rfl)
    -- The justification bits stay.
    (justificationBits : after.justificationBits = state.justificationBits := by rfl)
    -- The genesis time stays.
    (genesisTime : after.genesisTime = state.genesisTime := by rfl)
    -- The fork versions stay.
    (forkVersions : after.forkVersions = state.forkVersions := by rfl)
    -- The genesis validators root stays.
    (genesisValidatorsRoot : after.genesisValidatorsRoot = state.genesisValidatorsRoot := by rfl)
    -- The buffer of block roots stays.
    (blockRoots : after.blockRoots = state.blockRoots := by rfl)
    -- The latest block header stays.
    (latestBlockHeader : after.latestBlockHeader = state.latestBlockHeader := by rfl)
    -- The latest block hash stays.
    (latestBlockHash : after.latestBlockHash = state.latestBlockHash := by rfl)
    -- The latest bid stays.
    (latestExecutionPayloadBid :
      after.latestExecutionPayloadBid = state.latestExecutionPayloadBid := by rfl)
    -- The start of the sweep of withdrawals stays.
    (sweepStart : after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex :=
      by rfl)
    -- The registry of builders stays.
    (builders : after.builders = state.builders := by rfl)
    -- The start of the sweep of builders stays.
    (builderSweepStart : after.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex :=
      by rfl)
    -- The queue of partial withdrawals stays.
    (partialWithdrawals :
      after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by rfl)
    (pqRegistrations : ∀ heze,
      PqRegistrationsDistinct state heze → PqRegistrationsDistinct after heze := by
        intro _ held; exact held) :
    -- The step forms an epoch frame.
    EpochFrame state after :=
  ⟨Frame.of_validators sizes validators slot finalized previousJustified currentJustified
    justificationBits genesisTime forkVersions genesisValidatorsRoot sweepStart builders
    builderSweepStart partialWithdrawals pqRegistrations, blockRoots, latestBlockHeader,
    latestBlockHash, latestExecutionPayloadBid⟩

/-- From Altair, each byte of flags after a step is the byte at its position before, or zero.

A zero appears only at a position at or past the size of the registry before the step.

This holds for the flags of the previous epoch and for those of the current epoch. -/
def FlagsKeptOrZero (state after : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) (position : Nat) (flags : ParticipationFlags),
    ((after.previousEpochParticipation altair).data[position]? = some flags →
      (state.previousEpochParticipation altair).data[position]? = some flags ∨
        flags = 0 ∧ state.validators.data.size ≤ position) ∧
    ((after.currentEpochParticipation altair).data[position]? = some flags →
      (state.currentEpochParticipation altair).data[position]? = some flags ∨
        flags = 0 ∧ state.validators.data.size ≤ position)

theorem FlagsKeptOrZero.refl (state : BeaconState preset fork) : FlagsKeptOrZero state state :=
  fun _ _ _ => ⟨.inl, .inl⟩

/-- Two steps keep or zero each byte of flags, when the registry does not shrink between them. -/
theorem FlagsKeptOrZero.trans {first second third : BeaconState preset fork}
    (one : FlagsKeptOrZero first second) (two : FlagsKeptOrZero second third)
    (grows : first.validators.data.size ≤ second.validators.data.size) :
    FlagsKeptOrZero first third := fun altair position flags =>
  ⟨fun found => ((two altair position flags).1 found).elim (one altair position flags).1
      fun ⟨zero, late⟩ => .inr ⟨zero, Nat.le_trans grows late⟩,
    fun found => ((two altair position flags).2 found).elim (one altair position flags).2
      fun ⟨zero, late⟩ => .inr ⟨zero, Nat.le_trans grows late⟩⟩

/-- Two states with the same lists of flags keep each byte of flags. -/
theorem FlagsKeptOrZero.of_eq
    (previous : after.previousEpochParticipation = state.previousEpochParticipation)
    (current : after.currentEpochParticipation = state.currentEpochParticipation) :
    FlagsKeptOrZero state after := fun _ _ _ => by
  rw [previous, current]
  exact ⟨.inl, .inl⟩

/-- A frame that also keeps the buffer of block roots.

From Altair, each byte of flags after it is the byte at its position before, or zero.

Each step of a block other than an attestation forms such a frame, deposits included. -/
structure BlockFrame (state after : BeaconState preset fork) : Prop extends Frame state after where
  blockRoots : after.blockRoots = state.blockRoots
  flags : FlagsKeptOrZero state after

theorem BlockFrame.refl (state : BeaconState preset fork) : BlockFrame state state :=
  ⟨Frame.refl state, rfl, FlagsKeptOrZero.refl state⟩

theorem BlockFrame.trans {first second third : BeaconState preset fork}
    (one : BlockFrame first second) (two : BlockFrame second third) : BlockFrame first third :=
  ⟨one.toFrame.trans two.toFrame, two.blockRoots.trans one.blockRoots,
    one.flags.trans two.flags one.registryGrows⟩

/-- A step that keeps the registry, the number of balances and the fields of a block frame. -/
theorem BlockFrame.of_validators
    -- The registry and the balances keep their sizes.
    (sizes : SameSizes state after)
    -- The registry stays.
    (validators : after.validators = state.validators := by rfl)
    -- The slot stays.
    (slot : after.slot = state.slot := by rfl)
    -- The finalized checkpoint stays.
    (finalized : after.finalizedCheckpoint = state.finalizedCheckpoint := by rfl)
    -- The previous justified checkpoint stays.
    (previousJustified : after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint :=
      by rfl)
    -- The current justified checkpoint stays.
    (currentJustified : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint :=
      by rfl)
    -- The justification bits stay.
    (justificationBits : after.justificationBits = state.justificationBits := by rfl)
    -- The genesis time stays.
    (genesisTime : after.genesisTime = state.genesisTime := by rfl)
    -- The fork versions stay.
    (forkVersions : after.forkVersions = state.forkVersions := by rfl)
    -- The genesis validators root stays.
    (genesisValidatorsRoot : after.genesisValidatorsRoot = state.genesisValidatorsRoot := by rfl)
    -- The buffer of block roots stays.
    (blockRoots : after.blockRoots = state.blockRoots := by rfl)
    -- The flags of the previous epoch stay.
    (previousEpochParticipation :
      after.previousEpochParticipation = state.previousEpochParticipation := by rfl)
    -- The flags of the current epoch stay.
    (currentEpochParticipation :
      after.currentEpochParticipation = state.currentEpochParticipation := by rfl)
    -- The start of the sweep of withdrawals stays.
    (sweepStart : after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex :=
      by rfl)
    -- The registry of builders stays.
    (builders : after.builders = state.builders := by rfl)
    -- The start of the sweep of builders stays.
    (builderSweepStart : after.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex :=
      by rfl)
    -- The queue of partial withdrawals stays.
    (partialWithdrawals :
      after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by rfl)
    (pqRegistrations : ∀ heze,
      PqRegistrationsDistinct state heze → PqRegistrationsDistinct after heze := by
        intro _ held; exact held) :
    -- The step forms a block frame.
    BlockFrame state after :=
  ⟨Frame.of_validators sizes validators slot finalized previousJustified currentJustified
    justificationBits genesisTime forkVersions genesisValidatorsRoot sweepStart builders
    builderSweepStart partialWithdrawals pqRegistrations, blockRoots,
    FlagsKeptOrZero.of_eq previousEpochParticipation currentEpochParticipation⟩

/-- A fold whose every step is a block frame is a block frame. -/
theorem BlockFrame.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (frame : ∀ s x s', step s x = .ok s' → BlockFrame s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : BlockFrame state after :=
  foldlM_ok_invariant (BlockFrame state) (fun _ _ _ before ok => before.trans (frame _ _ _ ok))
    (BlockFrame.refl state) computed

/-- An epoch frame after which each byte of flags is the byte at its position before, or zero.

So it is also a block frame.

The mutators of a balance and of the exit queue form one.

So does a write to a validator that keeps its public key. -/
structure MutatorFrame (state after : BeaconState preset fork) : Prop extends EpochFrame state after
    where
  flags : FlagsKeptOrZero state after

theorem MutatorFrame.refl (state : BeaconState preset fork) : MutatorFrame state state :=
  ⟨EpochFrame.refl state, FlagsKeptOrZero.refl state⟩

theorem MutatorFrame.trans {first second third : BeaconState preset fork}
    (one : MutatorFrame first second) (two : MutatorFrame second third) :
    MutatorFrame first third :=
  ⟨one.toEpochFrame.trans two.toEpochFrame, one.flags.trans two.flags one.registryGrows⟩

theorem MutatorFrame.toBlockFrame (frame : MutatorFrame state after) : BlockFrame state after :=
  ⟨frame.toFrame, frame.blockRoots, frame.flags⟩

/-- A fold whose every step is a mutator frame is a mutator frame. -/
theorem MutatorFrame.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (frame : ∀ s x s', step s x = .ok s' → MutatorFrame s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : MutatorFrame state after :=
  foldlM_ok_invariant (MutatorFrame state) (fun _ _ _ before ok => before.trans (frame _ _ _ ok))
    (MutatorFrame.refl state) computed

/-! ## Mutators -/

theorem mem_of_getValidator {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator) : validator ∈ state.validators.data := by
  unfold getValidator at found
  split at found
  · rename_i read
    cases found
    exact Array.mem_of_getElem? read
  · cases found

/-- Replacing a validator by one that exits no later than it may withdraw keeps the order. -/
theorem ExitsOrdered.putValidator {index : Nat} {validator : Validator}
    (inside : index < state.validators.data.size)
    (ordered : ExitsOrdered state) (le : validator.exitEpoch ≤ validator.withdrawableEpoch) :
    ExitsOrdered (state.putValidator index inside validator) := by
  intro other member
  simp only [BeaconState.putValidator, RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact ordered other old
  · exact le

/-- Replacing a validator by one that holds zero in the omitted fields keeps them zero. -/
theorem KeysOfFork.putValidator {index : Nat} {validator : Validator}
    (inside : index < state.validators.data.size)
    (keys : KeysOfFork state) (fits : validator.KeysAt fork) :
    KeysOfFork (state.putValidator index inside validator) := by
  intro other member
  simp only [BeaconState.putValidator, RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact keys other old
  · exact fits

/-- A validator write keeps the key, and the fields that the layout of the fork gives back. -/
structure Validator.SameKeys (fork : Fork) (validator old : Validator) : Prop where
  pubkey : validator.pubkey = old.pubkey
  keysAt : old.KeysAt fork → validator.KeysAt fork

/-- A write of a validator that keeps the key at its position keeps the keys of the registry. -/
theorem validatorKeys_setValidatorAt {position : Nat} {validator old : Validator}
    (set : state.setValidatorAt position validator = .ok after)
    (found : getValidatorAt state position = .ok old) (key : validator.pubkey = old.pubkey) :
    validatorKeys after = validatorKeys state := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  -- The write changes the key at the position to the key it had.
  simp only [validatorKeys, BeaconState.putValidator, RootedForkList.data_set,
    Array.toList_set, List.map_set]
  rw [key, ← oldEq]
  have atKey : (state.validators.data.toList.map (·.pubkey))[position]'(by simpa using inside) =
      state.validators.data[position].pubkey := by simp
  rw [← atKey]
  exact List.set_getElem_self _

/-- A write of a validator that keeps the key at its index keeps the keys of the registry. -/
theorem validatorKeys_setValidator {index : ValidatorIndex} {validator old : Validator}
    (set : state.setValidator index validator = .ok after)
    (found : getValidator state index = .ok old) (key : validator.pubkey = old.pubkey) :
    validatorKeys after = validatorKeys state :=
  validatorKeys_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])
    (by rwa [← getValidator_eq_getValidatorAt]) key

/-- Replacing a validator at a plain position forms a mutator frame, under four conditions on it. -/
theorem frame_setValidatorAt_of_whole {position : Nat} {validator old : Validator}
    -- The write of `validator` at the position takes `state` to `after`.
    (set : state.setValidatorAt position validator = .ok after)
    -- The validator it replaces is `old`.
    (found : getValidatorAt state position = .ok old)
    -- The new validator keeps the public key of the old one.
    (key : validator.pubkey = old.pubkey)
    -- The new validator is slashed when the old one is.
    (slashed : old.slashed = true → validator.slashed = true)
    -- The new validator exits no later than it withdraws, when every validator of `state` does.
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    -- The new effective balance is aligned when the preset and `state` are aligned.
    (whole : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state →
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- It must keep its leanXMSS key and its VRF root too.
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) :
    -- The write forms a mutator frame.
    MutatorFrame state after := by
  have keys := validatorKeys_setValidatorAt set found key
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have sizes := sameSizes_putValidator state inside validator
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_eq sizes.1.symm,
    by rw [keys]; exact List.prefix_refl _, by unfold PubkeysDistinct; rw [keys]; exact id, ?_,
    balancesMatch_of_sameSizes sizes,
    fun ordered => ordered.putValidator inside (le ordered),
    fun maxAligned holds =>
      effectiveBalancesAligned_setValidatorAt holds (whole maxAligned holds) set,
    .of_kept (Nat.le_of_eq sizes.1.symm) rfl, .of_kept (fun _ => Nat.le_refl _) rfl,
    .of_kept (Nat.le_of_eq sizes.1.symm) rfl, Nat.le_trans (Nat.le_of_eq sizes.1),
    fun keys => keys.putValidator inside
      (keysKept (oldEq ▸ keys _ (Array.getElem_mem inside))), id, fun _ => id⟩,
    rfl, rfl, rfl, rfl⟩, .of_eq rfl rfl⟩
  -- Only the written position changes, and the new validator there is slashed if the old one was.
  intro i previous next before after marked
  simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set] at after
  split at after
  · rename_i equal
    subst i
    have same : previous = old := (Option.some.inj
      (before.symm.trans (Array.getElem?_eq_getElem inside))).trans oldEq
    cases after
    exact slashed (same ▸ marked)
  · cases before.symm.trans after
    exact marked

/-- Replacing a validator forms a mutator frame if the new one exits no later than it withdraws. -/
theorem frame_setValidator_of_whole {index : ValidatorIndex} {validator old : Validator}
    -- The write of `validator` at the validator index takes `state` to `after`.
    (set : state.setValidator index validator = .ok after)
    -- The validator it replaces is `old`.
    (found : getValidator state index = .ok old)
    -- The new validator keeps the public key of the old one.
    (key : validator.pubkey = old.pubkey)
    -- The new validator is slashed when the old one is.
    (slashed : old.slashed = true → validator.slashed = true)
    -- The new validator exits no later than it withdraws, when every validator of `state` does.
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    -- The new effective balance is aligned when the preset and `state` are aligned.
    (whole : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state →
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- It must keep its leanXMSS key and its VRF root too.
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) :
    -- The write forms a mutator frame.
    MutatorFrame state after :=
  frame_setValidatorAt_of_whole (by rwa [← setValidator_eq_setValidatorAt])
    (by rwa [← getValidator_eq_getValidatorAt]) key slashed le whole keysKept

/-- Replacing a validator by one with the same effective balance forms a mutator frame. -/
theorem frame_setValidator {index : ValidatorIndex} {validator old : Validator}
    -- The write of `validator` at the validator index takes `state` to `after`.
    (set : state.setValidator index validator = .ok after)
    -- The validator it replaces is `old`.
    (found : getValidator state index = .ok old)
    -- The new validator keeps the public key of the old one.
    (key : validator.pubkey = old.pubkey)
    -- The new validator is slashed when the old one is.
    (slashed : old.slashed = true → validator.slashed = true)
    -- The new validator exits no later than it withdraws, when every validator of `state` does.
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    -- The new validator keeps the effective balance of the old one.
    (balance : validator.effectiveBalance = old.effectiveBalance := by rfl)
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) :
    -- The write forms a mutator frame.
    MutatorFrame state after :=
  frame_setValidator_of_whole set found key slashed le (fun _ holds => by
    rw [balance]
    exact holds old (mem_of_getValidator found)) keysKept

theorem frame_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : MutatorFrame state after := by
  have sizes := sameSizes_increaseBalance computed
  rw [increaseBalance_frame computed] at sizes ⊢
  exact ⟨EpochFrame.of_validators sizes, .of_eq rfl rfl⟩

theorem frame_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : MutatorFrame state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  have sizes := sameSizes_setBalance set
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact ⟨EpochFrame.of_validators sizes, .of_eq rfl rfl⟩

theorem frame_exitEpochAndUpdateChurnAtFork {exitBalance : Gwei} {exitEpoch : Epoch}
    (computed : exitEpochAndUpdateChurnAtFork config state exitBalance = .ok (after, exitEpoch)) :
    MutatorFrame state after := by
  obtain ⟨validators, balances⟩ := exitEpochAndUpdateChurnAtFork_validators computed
  unfold exitEpochAndUpdateChurnAtFork at computed
  have sizes : SameSizes state after := ⟨by rw [validators], by rw [balances]⟩
  split at computed
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
    exact ⟨EpochFrame.of_validators sizes validators, .of_eq rfl rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, rfl, _⟩ := computed
    exact MutatorFrame.refl _

/-- Starting an exit sets a withdrawable epoch no earlier than the exit epoch. -/
theorem frame_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    MutatorFrame state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ |
      ⟨_, queued, exitEpoch, withdrawableEpoch, queue, summed, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact MutatorFrame.refl _
  · have same := (exitQueue_validators_removed queue).1
    have removed : MutatorFrame state (removeValidatorPqRegistration state index) :=
      ⟨EpochFrame.of_validators ⟨rfl, rfl⟩ (pqRegistrations := fun _ held =>
        ⟨removeValidatorPqRegistration_nodup held.1, removeValidatorPqRegistration_nodup held.2.1,
          held.2.2⟩), .of_eq rfl rfl⟩
    refine removed.trans ((frame_exitEpochAndUpdateChurnAtFork queue).trans
      (frame_setValidator (old := validator) set
        (by rw [getValidator, same]; exact found) rfl id fun _ => ?_))
    have sum := (addChecked_ok_iff.mp summed).2
    exact UInt64.le_iff_toNat_le.mpr (by simp only at sum ⊢; omega)

theorem frame_slashings (state : BeaconState preset fork) (slashings : RootedVector Gwei _) :
    MutatorFrame state { state with slashings } :=
  ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩

/-- Slashing a validator only delays its withdrawal. -/
theorem frame_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    MutatorFrame state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- The writes after the whistleblower is paid keep every field of a mutator frame.
  have tail : MutatorFrame run.whistleblowerPaid after := by
    rw [done, run.result_writes]
    exact ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  refine (frame_initiateValidatorExit run.exitedOk).trans <|
    ((frame_setValidator run.markedOk run.validatorOk rfl (fun _ => rfl)
      fun ordered => ?_).trans
      (frame_slashings _ _)).trans <|
    (frame_decreaseBalance run.loweredOk).trans <| (frame_increaseBalance run.raisedOk).trans <|
    (frame_increaseBalance run.whistleblowerPaidOk).trans tail
  refine UInt64.le_trans (ordered run.validator (mem_of_getValidator run.validatorOk)) ?_
  rw [UInt64.max_def]
  split
  · assumption
  · exact UInt64.le_refl _

/-! ## The steps of a block -/

theorem frame_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : BlockFrame state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact BlockFrame.of_validators ⟨rfl, rfl⟩

theorem frame_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : BlockFrame state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact BlockFrame.of_validators ⟨rfl, rfl⟩

theorem frame_processEth1Data {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : BlockFrame state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact BlockFrame.of_validators ⟨rfl, rfl⟩

theorem frame_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    BlockFrame state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact (frame_slashValidator slashed).toBlockFrame

theorem frame_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    BlockFrame step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (BlockFrame.refl _) fun _ _ slashed =>
    (frame_slashValidator slashed).toBlockFrame

theorem frame_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    BlockFrame state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_ok_invariant (fun step => BlockFrame state step.1)
    (fun _ _ _ before ok => before.trans (frame_slashIfSlashable ok))
    (show BlockFrame state (state, false).1 from BlockFrame.refl state) folded

theorem frame_setEpochParticipation (current : Bool)
    (participation : EpochParticipation preset fork) :
    Frame state (setEpochParticipation state current participation) := by
  rw [setEpochParticipation_eq]
  exact Frame.of_validators ⟨rfl, rfl⟩

/-- From Altair, an attestation sets flags, pays the proposer, and from Gloas weighs a payment. -/
theorem frame_processAttestationAltair {attestation : Attestation preset fork}
    {altair : .altair ≤ fork} {parentSlot : Slot}
    (computed :
      processAttestationAltair config checks state attestation altair parentSlot = .ok after) :
    Frame state after := by
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have last : Frame run.raised run.result := by
    rw [run.result_writes]
    exact Frame.of_validators ⟨rfl, rfl⟩
  exact (frame_setEpochParticipation _ _).trans
    ((frame_increaseBalance run.raisedOk).toFrame.trans last)

theorem frame_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Frame state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    exact frame_processAttestationAltair computed
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept
  all_goals
    obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact Frame.of_validators ⟨rfl, rfl⟩

/-- A new validator never shrinks the registry. -/
private theorem registryGrows_addValidatorToRegistry {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    state.validators.data.size ≤ after.validators.data.size := by
  rw [addValidatorToRegistry_validators_eq_push computed, Array.size_push]
  exact Nat.le_succ _

/-- A validator from a deposit has a whole number of increments as effective balance. -/
private theorem validatorOfDeposit_aligned (maxAligned : MaxEffectiveBalancesAligned preset)
    (pubkey : BLSPubkey) (withdrawalCredentials : Bytes32) (amount : Gwei)
    (extras : DepositExtras) :
    (validatorOfDeposit preset fork pubkey withdrawalCredentials amount extras).effectiveBalance %
      preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  exact min_sub_mod_mod_self _ (maxEffectiveBalanceAtFork_aligned maxAligned _)

/-- Adding a validator with a key that no validator has forms a mutator frame.

The new validator exits no later than it withdraws. -/
theorem frame_addValidatorToRegistry {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after)
    -- The key, in the form of the registry, must be one that no validator has.
    (fresh : depositRegistryKey fork pubkey ∉ validatorKeys state) :
    MutatorFrame state after := by
  have keys : validatorKeys after = validatorKeys state ++ [depositRegistryKey fork pubkey] := by
    simp [validatorKeys, addValidatorToRegistry_validators_eq_push computed,
      validatorOfDeposit, validatorOfRounded]
  -- It goes at the end of the registry, so the keys before stay a prefix.
  have kept : validatorKeys state <+: validatorKeys after := by
    rw [keys]
    exact List.prefix_append _ _
  -- Distinct keys stay distinct.
  have distinct : PubkeysDistinct state → PubkeysDistinct after := by
    unfold PubkeysDistinct
    intro unique
    simp only [keys, List.nodup_append]
    refine ⟨unique, by simp, ?_⟩
    intro a member b equal same
    have eq : b = depositRegistryKey fork pubkey := List.mem_singleton.mp equal
    exact fresh (eq ▸ same ▸ member)
  have slashed : ∀ (position : Nat) (old validator : Validator),
      state.validators.data[position]? = some old →
      after.validators.data[position]? = some validator →
      old.slashed = true → validator.slashed = true := by
    -- Each validator before stays where it was, and so stays slashed.
    intro position old validator found next marked
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    rw [addValidatorToRegistry_validators_eq_push computed, Array.getElem?_push_lt inside] at next
    rw [Array.getElem?_eq_getElem inside] at found
    cases found.symm.trans next
    exact marked
  have balances := balancesMatch_addValidatorToRegistry computed
  have exits : ExitsOrdered state → ExitsOrdered after := fun ordered validator member => by
    obtain ⟨_, found⟩ := Array.getElem?_of_mem member
    rcases addValidatorToRegistry_validator computed found with old | rfl
    · exact ordered validator (Array.mem_of_getElem? old)
    · simpa only [validatorOfDeposit, validatorOfRounded] using extras.ordered
  have aligned : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state →
      EffectiveBalancesAligned after := fun maxAligned holds validator member => by
    obtain ⟨_, found⟩ := Array.getElem?_of_mem member
    rcases addValidatorToRegistry_validator computed found with old | rfl
    · exact holds validator (Array.mem_of_getElem? old)
    · exact validatorOfDeposit_aligned maxAligned _ _ _ _
  have grows := registryGrows_addValidatorToRegistry computed
  -- The new validator has zero PQ fields before PQ, and the request form of its key from PQ.
  have keysFit : KeysOfFork state → KeysOfFork after := fun keys validator member => by
    obtain ⟨_, found⟩ := Array.getElem?_of_mem member
    rcases addValidatorToRegistry_validator computed found with old | rfl
    · exact keys validator (Array.mem_of_getElem? old)
    · by_cases pq : Fork.pq ≤ fork
      · simp [Validator.KeysAt, pq, validatorOfDeposit, validatorOfRounded, depositRegistryKey]
      · simp [Validator.KeysAt, pq, validatorOfDeposit, validatorOfRounded]
  have indexable : state.RegistryIndexable → after.RegistryIndexable := fun _ => by
    unfold BeaconState.RegistryIndexable
    rw [addValidatorToRegistry_validators_eq_push computed, Array.size_push]
    exact addValidatorToRegistry_size_lt computed
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  -- The new validator gets a zero byte of flags at the registry size, and each other byte stays.
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, grows, kept, distinct, slashed, balances,
    exits, aligned, .of_kept grows rfl, .of_kept (fun _ => Nat.le_refl _) rfl,
    .of_kept grows rfl, indexable, keysFit, id, fun _ => id⟩, rfl, rfl, rfl, rfl⟩,
    fun altair position flags => ⟨fun found => ?_, fun found => ?_⟩⟩
  · rw [run.previousOk altair position] at found
    split at found
    · rename_i hit
      exact .inr ⟨(Option.some.inj found).symm, by omega⟩
    · exact .inl found
  · rw [run.currentOk altair position] at found
    split at found
    · rename_i hit
      exact .inr ⟨(Option.some.inj found).symm, by omega⟩
    · exact .inl found

/-- The base laws that carry a reflexive, transitive relation through most steps of an epoch.

They leave out justification, the builder payments and the rotation of the flags.

They also leave out a write of the RANDAO mixes or of the lookahead of proposers.

They leave out new validators and the queue of pending deposits, which the frame base laws add. -/
structure EpochBaseLaws (R : BeaconState preset fork → BeaconState preset fork → Prop) : Prop where
  refl : ∀ state, R state state
  trans : ∀ {first second third}, R first second → R second third → R first third
  -- A validator write at a plain position must relate its states when it meets four conditions.
  setValidatorAt : ∀ {state after : BeaconState preset fork} {position : Nat}
    {validator old : Validator},
    state.setValidatorAt position validator = .ok after →
    getValidatorAt state position = .ok old →
    -- It keeps the BLS key, the leanXMSS key and the VRF root of the old validator.
    validator.SameKeys fork old →
    -- It keeps the slashed flag of the old validator.
    validator.slashed = old.slashed →
    -- Its exit comes no later than its withdrawal, when the exits of the state are ordered.
    (ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch) →
    -- Its effective balance is a whole number of increments, when the preset and state are aligned.
    (MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state →
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0) → R state after
  -- The other laws cover balance changes, exits and record updates.
  increaseBalance : ∀ {state after index delta},
    increaseBalance state index delta = .ok after → R state after
  decreaseBalance : ∀ {state after index delta},
    decreaseBalance state index delta = .ok after → R state after
  initiateValidatorExit : ∀ {config state after index},
    initiateValidatorExit config state index = .ok after → R state after
  eth1DataVotes : ∀ state votes, R state { state with eth1DataVotes := votes }
  inactivityScores : ∀ state scores, R state { state with inactivityScores := scores }
  slashings : ∀ state slashings, R state { state with slashings }
  historicalRoots : ∀ state historicalRoots, R state { state with historicalRoots }
  historicalSummaries : ∀ state summaries, R state { state with historicalSummaries := summaries }
  participationRecords : ∀ state, R state
    { state with previousEpochAttestations := state.currentEpochAttestations
                 currentEpochAttestations := fun _ => ⟨#[], by simp⟩ }
  pendingConsolidations : ∀ state consolidations,
    R state { state with pendingConsolidations := consolidations }
  syncCommittees : ∀ state current next,
    R state { state with currentSyncCommittee := current, nextSyncCommittee := next }
  ptcWindow : ∀ state window, R state { state with ptcWindow := window }
  aggregationWindow : ∀ state window,
    R state { state with aggregationCommitteeWindow := window }

/-- The base laws, plus a write of the RANDAO mixes and a write of the lookahead of proposers. -/
structure EpochStepLaws (R : BeaconState preset fork → BeaconState preset fork → Prop) : Prop
    extends EpochBaseLaws R where
  randaoMixes : ∀ state randaoMixes, R state { state with randaoMixes }
  proposerLookahead : ∀ state lookahead, R state { state with proposerLookahead := lookahead }

/-- The base laws of the epoch steps, with new validators and the queue of pending deposits.

A new validator with a key that no validator has must relate its states.

So must a write of the queue of pending deposits and of the deposit balance to consume. -/
structure EpochFrameBaseLaws (R : BeaconState preset fork → BeaconState preset fork → Prop) : Prop
    extends EpochBaseLaws R where
  addValidatorToRegistry : ∀ {state after pubkey withdrawalCredentials amount extras},
    addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after →
    depositRegistryKey fork pubkey ∉ validatorKeys state → R state after
  pendingDeposits : ∀ state deposits carried, R state
    { state with pendingDeposits := deposits, depositBalanceToConsume := carried }

/-- The laws that carry a reflexive, transitive relation through most steps of an epoch.

They are the laws of the steps and the base laws of the frame.

They leave out justification, the builder payments and the rotation of the flags. -/
structure EpochFrameLaws (R : BeaconState preset fork → BeaconState preset fork → Prop) : Prop
    extends EpochStepLaws R, EpochFrameBaseLaws R

/-- The mutator frame satisfies the frame laws of the epoch steps.

So each step of an epoch after justification, other than the rotation of the flags, forms one. -/
theorem mutatorEpochFrameLaws : EpochFrameLaws (@MutatorFrame preset fork) where
  refl := MutatorFrame.refl
  trans := MutatorFrame.trans
  setValidatorAt := fun set found keys flag le whole =>
    frame_setValidatorAt_of_whole set found keys.pubkey (fun marked => flag.trans marked) le whole
      keys.keysAt
  increaseBalance := frame_increaseBalance
  decreaseBalance := frame_decreaseBalance
  initiateValidatorExit := frame_initiateValidatorExit
  addValidatorToRegistry := frame_addValidatorToRegistry
  eth1DataVotes _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  inactivityScores _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  slashings := frame_slashings
  randaoMixes _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  historicalRoots _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  historicalSummaries _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  participationRecords _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  pendingDeposits _ _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  pendingConsolidations _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  syncCommittees _ _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  proposerLookahead _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  ptcWindow _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩
  aggregationWindow _ _ := ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩

/-- The block frame satisfies the frame laws of the epoch steps, since each mutator frame is one. -/
theorem blockEpochFrameLaws : EpochFrameLaws (@BlockFrame preset fork) where
  refl := BlockFrame.refl
  trans := BlockFrame.trans
  setValidatorAt set found key flag le whole :=
    (mutatorEpochFrameLaws.setValidatorAt set found key flag le whole).toBlockFrame
  increaseBalance computed := (frame_increaseBalance computed).toBlockFrame
  decreaseBalance computed := (frame_decreaseBalance computed).toBlockFrame
  initiateValidatorExit computed := (frame_initiateValidatorExit computed).toBlockFrame
  addValidatorToRegistry added fresh := (frame_addValidatorToRegistry added fresh).toBlockFrame
  eth1DataVotes state votes := (mutatorEpochFrameLaws.eth1DataVotes state votes).toBlockFrame
  inactivityScores state scores :=
    (mutatorEpochFrameLaws.inactivityScores state scores).toBlockFrame
  slashings state slashings := (frame_slashings state slashings).toBlockFrame
  randaoMixes state mixes := (mutatorEpochFrameLaws.randaoMixes state mixes).toBlockFrame
  historicalRoots state roots := (mutatorEpochFrameLaws.historicalRoots state roots).toBlockFrame
  historicalSummaries state summaries :=
    (mutatorEpochFrameLaws.historicalSummaries state summaries).toBlockFrame
  participationRecords state := (mutatorEpochFrameLaws.participationRecords state).toBlockFrame
  pendingDeposits state deposits carried :=
    (mutatorEpochFrameLaws.pendingDeposits state deposits carried).toBlockFrame
  pendingConsolidations state consolidations :=
    (mutatorEpochFrameLaws.pendingConsolidations state consolidations).toBlockFrame
  syncCommittees state current next :=
    (mutatorEpochFrameLaws.syncCommittees state current next).toBlockFrame
  proposerLookahead state lookahead :=
    (mutatorEpochFrameLaws.proposerLookahead state lookahead).toBlockFrame
  ptcWindow state window := (mutatorEpochFrameLaws.ptcWindow state window).toBlockFrame
  aggregationWindow state window :=
    (mutatorEpochFrameLaws.aggregationWindow state window).toBlockFrame

/-- Two relations that satisfy the laws of the steps satisfy them together. -/
theorem EpochStepLaws.and {R S : BeaconState preset fork → BeaconState preset fork → Prop}
    (one : EpochStepLaws R) (two : EpochStepLaws S) :
    EpochStepLaws (fun state after => R state after ∧ S state after) where
  refl state := ⟨one.refl state, two.refl state⟩
  trans first second := ⟨one.trans first.1 second.1, two.trans first.2 second.2⟩
  setValidatorAt set found key flag le whole :=
    ⟨one.setValidatorAt set found key flag le whole,
      two.setValidatorAt set found key flag le whole⟩
  increaseBalance computed := ⟨one.increaseBalance computed, two.increaseBalance computed⟩
  decreaseBalance computed := ⟨one.decreaseBalance computed, two.decreaseBalance computed⟩
  initiateValidatorExit computed :=
    ⟨one.initiateValidatorExit computed, two.initiateValidatorExit computed⟩
  eth1DataVotes state votes := ⟨one.eth1DataVotes state votes, two.eth1DataVotes state votes⟩
  inactivityScores state scores :=
    ⟨one.inactivityScores state scores, two.inactivityScores state scores⟩
  slashings state slashings := ⟨one.slashings state slashings, two.slashings state slashings⟩
  historicalRoots state roots := ⟨one.historicalRoots state roots, two.historicalRoots state roots⟩
  historicalSummaries state summaries :=
    ⟨one.historicalSummaries state summaries, two.historicalSummaries state summaries⟩
  participationRecords state := ⟨one.participationRecords state, two.participationRecords state⟩
  pendingConsolidations state consolidations :=
    ⟨one.pendingConsolidations state consolidations,
      two.pendingConsolidations state consolidations⟩
  syncCommittees state current next :=
    ⟨one.syncCommittees state current next, two.syncCommittees state current next⟩
  ptcWindow state window := ⟨one.ptcWindow state window, two.ptcWindow state window⟩
  aggregationWindow state window :=
    ⟨one.aggregationWindow state window, two.aggregationWindow state window⟩
  randaoMixes state mixes := ⟨one.randaoMixes state mixes, two.randaoMixes state mixes⟩
  proposerLookahead state lookahead :=
    ⟨one.proposerLookahead state lookahead, two.proposerLookahead state lookahead⟩

namespace EpochBaseLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochBaseLaws R)

include laws

/-- A fold relates its start to its result when each step relates its input to its output. -/
theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (frame : ∀ s x s', step s x = .ok s' → R s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : R state after :=
  foldlM_ok_invariant (R state) (fun _ _ _ before ok => laws.trans before (frame _ _ _ ok))
    (laws.refl state) computed

/-- A validator write follows the relation when it meets the four conditions of a write. -/
theorem setValidator {index : ValidatorIndex} {validator old : Validator}
    -- The write of `validator` at the validator index takes `state` to `after`.
    (set : state.setValidator index validator = .ok after)
    -- The validator it replaces is `old`.
    (found : getValidator state index = .ok old)
    -- The new validator keeps the public key of the old validator.
    (key : validator.pubkey = old.pubkey)
    -- The new validator keeps the slashed flag of the old validator.
    (flag : validator.slashed = old.slashed)
    -- Its exit comes no later than its withdrawal, when the exits of the state are ordered.
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    -- Its effective balance is a whole number of increments, when the preset and state are aligned.
    (whole : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state →
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- It keeps the leanXMSS key and the VRF root of the old validator.
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) : R state after :=
  laws.setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])
    (by rwa [← getValidator_eq_getValidatorAt]) ⟨key, keysKept⟩ flag le whole

/-- A validator write that keeps the effective balance follows the relation.

It must also keep the public key and the slashed flag.

It must exit no later than it withdraws, when the exits of the state are ordered. -/
theorem setValidator_of_sameBalance {index : ValidatorIndex} {validator old : Validator}
    (set : state.setValidator index validator = .ok after)
    (found : getValidator state index = .ok old)
    (key : validator.pubkey = old.pubkey) (flag : validator.slashed = old.slashed)
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    (balance : validator.effectiveBalance = old.effectiveBalance := by rfl)
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) : R state after :=
  laws.setValidator set found key flag le (fun _ holds => by
    rw [balance]
    exact holds old (mem_of_getValidator found)) keysKept

/-- A validator write at a plain position follows the relation when it keeps the balance.

It must keep the public key and the slashed flag of the old validator.

Its exit must come no later than its withdrawal, when the exits of the state are ordered. -/
theorem setValidatorAt_of_sameBalance {position : Nat} {validator old : Validator}
    (set : state.setValidatorAt position validator = .ok after)
    (found : getValidatorAt state position = .ok old)
    (key : validator.pubkey = old.pubkey) (flag : validator.slashed = old.slashed)
    (le : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch)
    (balance : validator.effectiveBalance = old.effectiveBalance := by rfl)
    (keysKept : old.KeysAt fork → validator.KeysAt fork := by
      intro keys; simpa only [Validator.KeysAt] using keys) : R state after :=
  laws.setValidatorAt set found ⟨key, keysKept⟩ flag le fun _ holds => by
    rw [balance]
    exact holds old (mem_of_getValidatorAt found)

theorem processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : Consensus.processVoluntaryExit config checks state signed = .ok after) :
    R state after :=
  laws.initiateValidatorExit (processVoluntaryExit_initiates computed)

theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : Consensus.processBlsToExecutionChange config checks state signed = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  have found := run.validatorOk
  have set := run.nextOk
  exact laws.setValidator_of_sameBalance set found rfl rfl fun ordered =>
    ordered run.validator (mem_of_getValidator found)

theorem applySyncReward {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    (computed : Consensus.applySyncReward reward proposerReward proposer state member = .ok after) :
    R state after := by
  cases signed : member.2
  · exact laws.decreaseBalance ((applySyncReward_ok_iff_of_unsigned signed).mp computed)
  · obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed signed computed
    exact laws.trans (laws.increaseBalance run.raisedOk) (laws.increaseBalance run.paidOk)

theorem processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : Consensus.processSyncAggregate config checks state altair aggregate = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  exact laws.foldlM (fun _ _ _ ok => laws.applySyncReward ok) folded

theorem processVoluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (computed : Consensus.processVoluntaryExitRequest config state pq request = .ok after) :
    R state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, _, exited⟩
  · exact laws.refl _
  · exact laws.initiateValidatorExit exited

end EpochBaseLaws

namespace EpochFrameBaseLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochFrameBaseLaws R)

include laws

theorem applyPendingDeposit {deposit : PendingDeposit}
    (computed : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    R state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨⟨fresh, -⟩, added⟩
  · exact laws.refl _
  · exact laws.increaseBalance raised
  · exact laws.addValidatorToRegistry added fresh

end EpochFrameBaseLaws

namespace EpochFrameLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochFrameLaws R)

include laws

theorem applyDepositElectra {electra : .pectra ≤ fork} {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (computed : Consensus.applyDepositElectra config checks state electra pubkey
      withdrawalCredentials amount signature = .ok after) :
    R state after := by
  unfold Consensus.applyDepositElectra at computed
  split at computed
  · rename_i absent
    have fresh : depositRegistryKey fork pubkey ∉ validatorKeys state := by
      simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at absent
      simpa [validatorKeys, List.mem_map] using absent
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, added, pushed⟩ := computed
      obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
      exact laws.trans (laws.addValidatorToRegistry added fresh) (laws.pendingDeposits _ _ _)
    · cases computed
      exact laws.refl _
  · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
    exact laws.pendingDeposits _ _ _

theorem applyDeposit {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {signature : BLSSignature}
    (computed : Consensus.applyDeposit config checks state pubkey withdrawalCredentials amount
      signature = .ok after) :
    R state after := by
  unfold Consensus.applyDeposit at computed
  split at computed
  · exact laws.applyDepositElectra computed
  · exact laws.applyPendingDeposit computed

end EpochFrameLaws

/-- Execution requests run the deposit, withdrawal and consolidation folds in order. -/
theorem processExecutionRequests_folds {body : BeaconBlockBody preset fork}
    -- The fork is Electra or later, and before Gloas.
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    -- The execution requests of the body take `state` to `after`.
    (computed : processExecutionRequests config state body electra = .ok after) :
    -- The deposit requests run first, then the withdrawal requests, then the consolidations.
    ∃ deposited withdrawn,
      -- The deposit requests take `state` to `deposited`.
      (body.executionRequests electra).deposits.data.toList.foldlM
        (processDepositRequest · electra.1 ·) state = .ok deposited ∧
      -- The withdrawal requests take `deposited` to `withdrawn`.
      (body.executionRequests electra).withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · electra.1 ·) deposited = .ok withdrawn ∧
      -- The consolidation requests take `withdrawn` to `after`.
      (body.executionRequests electra).consolidations.data.toList.foldlM
        (processConsolidationRequest config · electra.1 ·) withdrawn = .ok after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨deposited, depositsOk, withdrawn, withdrawalsOk, consolidationsOk⟩ := computed
  exact ⟨deposited, withdrawn, depositsOk, withdrawalsOk, consolidationsOk⟩

/-- A reflexive, transitive relation preserved by each request holds across the request folds. -/
theorem processExecutionRequests_step_of
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    -- Each deposit request relates its states.
    (deposit : ∀ {s t} {electra : .pectra ≤ fork} {request : DepositRequest},
      processDepositRequest s electra request = .ok t → R s t)
    -- Each withdrawal request relates its states.
    (withdrawal : ∀ {s t} {electra : .pectra ≤ fork} {request : WithdrawalRequest},
      processWithdrawalRequest config s electra request = .ok t → R s t)
    -- Each consolidation request relates its states.
    (consolidation : ∀ {s t} {electra : .pectra ≤ fork} {request : ConsolidationRequest},
      processConsolidationRequest config s electra request = .ok t → R s t)
    -- A block body, at a fork from Electra and before Gloas.
    {body : BeaconBlockBody preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    -- The execution requests of the body take `state` to `after`.
    (computed : processExecutionRequests config state body electra = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  obtain ⟨_, _, depositsOk, withdrawalsOk, consolidationsOk⟩ :=
    processExecutionRequests_folds computed
  exact trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => deposit ok) depositsOk) <|
    trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => withdrawal ok) withdrawalsOk)
      (foldlM_ok_rel R refl trans (fun _ _ _ ok => consolidation ok) consolidationsOk)

theorem frame_applyDepositElectra {electra : .pectra ≤ fork} {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (computed : applyDepositElectra config checks state electra pubkey withdrawalCredentials
      amount signature = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.applyDepositElectra computed

theorem frame_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.applyPendingDeposit computed

theorem frame_applyDeposit {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {signature : BLSSignature}
    (computed :
      applyDeposit config checks state pubkey withdrawalCredentials amount signature = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.applyDeposit computed

theorem frame_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.processVoluntaryExit computed

/-! ## Requests of the execution layer -/

theorem frame_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    BlockFrame state after := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok computed
  exact BlockFrame.of_validators ⟨rfl, rfl⟩

theorem frame_computeExitEpochAndUpdateChurn {electra : .pectra ≤ fork} {exitBalance : Gwei}
    {epoch : Epoch}
    (computed :
      computeExitEpochAndUpdateChurn config state electra exitBalance = .ok (after, epoch)) :
    BlockFrame state after := by
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  exact BlockFrame.of_validators ⟨rfl, rfl⟩

theorem frame_computeConsolidationEpochAndUpdateChurn {electra : .pectra ≤ fork} {balance : Gwei}
    {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    BlockFrame state after := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  exact BlockFrame.of_validators ⟨rfl, rfl⟩

/-- A write of a start of the sweep of withdrawals inside the registry forms a block frame. -/
theorem frame_setSweepStart (state : BeaconState preset fork) {value : ValidatorIndex}
    (inside : value.toNat < state.validators.data.size) :
    BlockFrame state { state with nextWithdrawalValidatorIndex := fun _ => value } :=
  ⟨Frame.of_registry ⟨rfl, rfl⟩ (fun _ _ => .inl inside)
    (.of_kept (fun _ => Nat.le_refl _) rfl) (.of_kept (Nat.le_refl _) rfl) id, rfl,
    .of_eq rfl rfl⟩

/-- A write of a start of the sweep of builders inside their registry forms a block frame. -/
theorem frame_setBuilderSweepStart (state : BeaconState preset fork)
    {gloas : .glamsterdam ≤ fork} {value : BuilderIndex}
    (inside : value.toNat < (state.builders gloas).data.size) :
    BlockFrame state { state with nextWithdrawalBuilderIndex := fun _ => value } :=
  ⟨Frame.of_registry ⟨rfl, rfl⟩ (.of_kept (Nat.le_refl _) rfl) (fun _ _ => .inl inside)
    (.of_kept (Nat.le_refl _) rfl) id, rfl, .of_eq rfl rfl⟩

/-- A write of a registry of builders that is no shorter forms a block frame.

Its builders must fit the layout of the fork when those before do. -/
theorem frame_setBuilders (state : BeaconState preset fork)
    (builders : Since .glamsterdam fork (Builders fork))
    (grows : ∀ gloas : .glamsterdam ≤ fork,
      (state.builders gloas).data.size ≤ (builders gloas).data.size)
    (keys : BuilderKeysOfFork state → BuilderKeysOfFork { state with builders }) :
    BlockFrame state { state with builders } :=
  ⟨Frame.of_registry ⟨rfl, rfl⟩ (.of_kept (Nat.le_refl _) rfl) (.of_kept grows rfl)
    (.of_kept (Nat.le_refl _) rfl) keys, rfl, .of_eq rfl rfl⟩

/-- Replacing a builder of the registry by one that fits the layout forms a block frame. -/
theorem frame_putBuilder (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    {index : Nat} (inside : index < (state.builders gloas).data.size) (builder : Builder)
    (fits : BuilderKeysOfFork state → builder.KeysAt fork) :
    BlockFrame state (state.putBuilder gloas index inside builder) :=
  frame_setBuilders state _ (fun _ => Nat.le_of_eq (by simp)) fun keys =>
    keys.putBuilder inside (fits keys)

/-- A write of a queue of partial withdrawals whose entries name validators forms a block frame.

The new entries must name validators only when those of the old queue do. -/
theorem frame_setPendingPartialWithdrawals (state : BeaconState preset fork)
    (queue : Since .pectra fork (PendingPartialWithdrawals preset fork))
    (inside : PartialWithdrawalsInside state →
      PartialWithdrawalsInside { state with pendingPartialWithdrawals := queue }) :
    BlockFrame state { state with pendingPartialWithdrawals := queue } :=
  ⟨Frame.of_registry ⟨rfl, rfl⟩ (.of_kept (Nat.le_refl _) rfl)
    (.of_kept (fun _ => Nat.le_refl _) rfl) inside id, rfl, .of_eq rfl rfl⟩

/-- Dropping the first entries of the queue of partial withdrawals forms a block frame. -/
theorem frame_updatePendingPartialWithdrawals (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (count : UInt64) :
    BlockFrame state (updatePendingPartialWithdrawals state electra count) :=
  frame_setPendingPartialWithdrawals state _ fun holds _ entry member => by
    -- Each entry that stays was in the queue before.
    refine holds electra entry ?_
    simp only [Array.mem_def, Array.toList_extract, List.extract_eq_take_drop] at member ⊢
    exact List.mem_of_mem_drop (List.mem_of_mem_take member)

/-! ### Relations through the steps of a block

These steps take one more law.

The relation holds across each step that keeps the registry and forms a block frame. -/

namespace EpochFrameLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochFrameLaws R)
  (keep : ∀ {state after : BeaconState preset fork}, BlockFrame state after →
    after.validators = state.validators → R state after)

include laws keep

theorem processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : Consensus.processDeposit config checks before state deposit = .ok after) :
    R state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  exact laws.trans (keep (after := { state with eth1DepositIndex := fun _ => next })
    (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl) (laws.applyDeposit applied)

/-- A request of a partial withdrawal follows the relation.

The request must name a validator of the registry. -/
theorem requestPartialWithdrawal {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {validator : Validator} {amount owed : Gwei}
    (inside : index.toNat < state.validators.data.size)
    (computed : Consensus.requestPartialWithdrawal config state electra index validator amount
      owed = .ok after) :
    R state after := by
  rcases requestPartialWithdrawal_steps computed with
      rfl | ⟨_, churnedState, _, _, pending, churned, -, appended, rfl⟩
  · exact laws.refl _
  · have validators := (computeExitEpochAndUpdateChurn_earliest churned).2.1
    refine keep ((frame_computeExitEpochAndUpdateChurn churned).trans
      (frame_setPendingPartialWithdrawals _ _ fun holds _ entry member => ?_)) validators
    -- The queue gains one entry, which names the validator of the request.
    change entry ∈ pending.data at member
    rw [appendWithinLimit_data appended, Array.mem_push] at member
    rcases member with old | rfl
    · exact holds electra entry old
    · show index.toNat < churnedState.validators.data.size
      rw [validators]
      exact inside

theorem processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : Consensus.processWithdrawalRequest config state electra request = .ok after) :
    R state after := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, accepted, withdrawn⟩
  · exact laws.refl _
  · exact laws.initiateValidatorExit exited
  · exact laws.requestPartialWithdrawal keep accepted.lt_size withdrawn

theorem queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : Consensus.queueExcessActiveBalance state electra index = .ok after) :
    R state after := by
  have sizes := sameSizes_queueExcessActiveBalance computed
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  -- With an excess only the balances and the pending deposits change.
  · rw [run.result_writes] at sizes ⊢
    exact keep (BlockFrame.of_validators sizes) rfl
  -- Without an excess the state stays.
  · rw [run.result_of_not_lt above]
    exact laws.refl _

theorem switchToCompoundingValidator {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : Consensus.switchToCompoundingValidator state electra index = .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  exact laws.trans (laws.setValidator_of_sameBalance run.switchedOk run.validatorOk rfl rfl
    fun ordered => ordered run.validator (mem_of_getValidator run.validatorOk))
    (laws.queueExcessActiveBalance keep run.queuedOk)

theorem queueConsolidation {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (computed : Consensus.queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) :
    R state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have sum := (addChecked_ok_iff.mp run.withdrawalOk).2
  obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have le : run.churn.epoch ≤ run.withdrawal :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have validators := (computeConsolidationEpochAndUpdateChurn_earliest run.churned).2.1
  refine laws.trans (keep (frame_computeConsolidationEpochAndUpdateChurn run.churned) validators) <|
    laws.trans (laws.setValidator (old := state.validators.data[sourceIndex.toNat]) run.writtenOk
      (by simp [getValidator_eq_getValidatorAt, getValidatorAt, inside]) rfl rfl
      (fun _ => le) fun _ holds => holds state.validators.data[sourceIndex.toNat]
        (Array.getElem_mem inside))
      (keep (BlockFrame.of_validators ⟨rfl, rfl⟩ (pqRegistrations := fun _ held =>
        ⟨removeValidatorPqRegistration_nodup held.1, removeValidatorPqRegistration_nodup held.2.1,
          held.2.2⟩)) rfl)

theorem processConsolidationRequest {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (computed : Consensus.processConsolidationRequest config state electra request = .ok after) :
    R state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact laws.refl _
  · exact laws.switchToCompoundingValidator keep switched
  · exact laws.queueConsolidation keep accepted.sourceAt queued

theorem processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : Consensus.processExecutionRequests config state body electra = .ok after) :
    R state after :=
  processExecutionRequests_step_of R laws.refl (fun one two => laws.trans one two)
    (fun ok => keep (frame_processDepositRequest ok) (validators_processDepositRequest ok))
    (fun ok => laws.processWithdrawalRequest keep ok)
    (fun ok => laws.processConsolidationRequest keep ok) computed

theorem applyWithdrawal {withdrawal : Withdrawal}
    (computed : Consensus.applyWithdrawal state withdrawal = .ok after) : R state after := by
  obtain ⟨run, ⟨named, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · -- The builder keeps its keys, with a lower balance.
    refine keep (frame_putBuilder _ _ _ _ fun keys => ?_) rfl
    have fits := keys.getBuilder (run.builderOk named)
    exact fits
  · exact laws.decreaseBalance lowered

omit laws keep in
/-- Moving the next withdrawal index preserves a relation kept by its setter. -/
theorem updateNextWithdrawalIndex_of (refl : ∀ s, R s s)
    (setIndex : ∀ (s : BeaconState preset fork) value,
      R s { s with nextWithdrawalIndex := value }) {withdrawals : Array Withdrawal}
    (computed : Consensus.updateNextWithdrawalIndex state withdrawals = .ok after) :
    R state after := by
  unfold Consensus.updateNextWithdrawalIndex at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact setIndex _ _
  · cases computed
    exact refl _

theorem updateNextWithdrawalIndex {withdrawals : Array Withdrawal}
    (computed : Consensus.updateNextWithdrawalIndex state withdrawals = .ok after) :
    R state after :=
  updateNextWithdrawalIndex_of laws.refl
    (fun _ _ => keep (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl) computed

omit laws keep in
/-- Moving the validator sweep preserves a relation kept by a write inside the registry. -/
theorem updateNextWithdrawalValidatorIndex_of
    -- The write need only relate its states when the new start is inside the registry.
    (setIndex : ∀ (s : BeaconState preset fork) (value : ValidatorIndex),
      value.toNat < s.validators.data.size →
      R s { s with nextWithdrawalValidatorIndex := fun _ => value })
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    {withdrawals : Array Withdrawal}
    -- Moving the start of the validator sweep after `withdrawals` takes `state` to `after`.
    (computed : Consensus.updateNextWithdrawalValidatorIndex state capella withdrawals =
      .ok after) :
    -- `R` relates `state` to `after`.
    R state after := by
  unfold Consensus.updateNextWithdrawalValidatorIndex at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨next, _, computed⟩ := computed
  split at computed
  · cases computed
  · rename_i nonempty
    cases computed
    -- The new start is a remainder by the size of the registry, which is not zero.
    refine setIndex _ _ ?_
    have below := Nat.mod_lt next.toNat (Nat.pos_of_ne_zero nonempty)
    rw [toNat_toUInt64 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) next.toNat_lt)]
    exact below

omit laws in
theorem updateNextWithdrawalValidatorIndex {capella : .shapella ≤ fork}
    {withdrawals : Array Withdrawal}
    (computed : Consensus.updateNextWithdrawalValidatorIndex state capella withdrawals =
      .ok after) : R state after :=
  updateNextWithdrawalValidatorIndex_of
    (fun s _ inside => keep (frame_setSweepStart s inside) rfl) computed

omit laws keep in
private theorem updateNextWithdrawalBuilderIndex_of
    -- `R` relates each state to itself.
    (refl : ∀ s, R s s)
    -- The write need only relate its states when the new start is inside the registry of builders.
    (setIndex : ∀ (s : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
      (value : BuilderIndex), value.toNat < (s.builders gloas).data.size →
      R s { s with nextWithdrawalBuilderIndex := fun _ => value })
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {count : UInt64}
    -- Moving the start of the builder sweep by `count` takes `state` to `after`.
    (computed : Consensus.updateNextWithdrawalBuilderIndex state gloas count = .ok after) :
    -- `R` relates `state` to `after`.
    R state after := by
  unfold Consensus.updateNextWithdrawalBuilderIndex at computed
  dsimp only at computed
  split at computed
  · cases computed
    exact refl _
  · rename_i nonempty
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨next, _, rfl⟩ := computed
    -- The new start is a remainder by the number of builders, which is not zero.
    refine setIndex _ gloas _ ?_
    have below := Nat.mod_lt next.toNat (Nat.pos_of_ne_zero nonempty)
    rw [toNat_toUInt64 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) next.toNat_lt)]
    exact below

omit laws in
theorem updateNextWithdrawalBuilderIndex {gloas : .glamsterdam ≤ fork} {count : UInt64}
    (computed : Consensus.updateNextWithdrawalBuilderIndex state gloas count = .ok after) :
    R state after :=
  updateNextWithdrawalBuilderIndex_of (fun s => keep (BlockFrame.refl s) rfl)
    (fun s _ _ inside => keep (frame_setBuilderSweepStart s inside) rfl) computed

end EpochFrameLaws

/-- A relation that records the partial-queue update holds across the expected withdrawals. -/
theorem applyExpectedWithdrawals_of_partialUpdate
    -- `R` holds across each step but the partial-queue update, and `S` records that update.
    (R S : BeaconState preset fork → BeaconState preset fork → Prop)
    -- `R` relates each state to itself.
    (refl : ∀ s, R s s)
    -- `R` is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- An `R` step followed by an `S` step is an `S` step.
    (beforePartials : ∀ {s m t}, R s m → S m t → S s t)
    -- An `S` step followed by an `R` step is an `S` step.
    (afterPartials : ∀ {s m t}, S s m → R m t → S s t)
    -- Each applied withdrawal is an `R` step.
    (withdraw : ∀ {s t} {w : Withdrawal}, applyWithdrawal s w = .ok t → R s t)
    -- Each write of the next withdrawal index is an `R` step.
    (setIndex : ∀ (s : BeaconState preset fork) value,
      R s { s with nextWithdrawalIndex := value })
    -- A write of the validator sweep start is an `R` step when it is inside the registry.
    (setValidatorIndex : ∀ (s : BeaconState preset fork) (value : ValidatorIndex),
      value.toNat < s.validators.data.size →
      R s { s with nextWithdrawalValidatorIndex := fun _ => value })
    -- From Gloas, a write of the builder sweep start inside the builder registry is an `R` step.
    (setBuilderIndex : ∀ (s : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
      (value : BuilderIndex), value.toNat < (s.builders gloas).data.size →
      R s { s with nextWithdrawalBuilderIndex := fun _ => value })
    -- Each write of the withdrawals that the next payload must carry is an `R` step.
    (setPayload : ∀ (s : BeaconState preset fork) value,
      R s { s with payloadExpectedWithdrawals := value })
    -- Each write of the queue of builder withdrawals is an `R` step.
    (setBuilders : ∀ (s : BeaconState preset fork) value,
      R s { s with builderPendingWithdrawals := value })
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    -- From Electra, dropping the queued partial withdrawals that `expected` read is an `S` step.
    (dropPartials : ∀ (s : BeaconState preset fork) (electra : .pectra ≤ fork),
      S s (updatePendingPartialWithdrawals s electra expected.processedPartialWithdrawalsCount))
    -- Before Electra, where no update happens, `S` relates each state to itself.
    (beforeElectra : ¬ .pectra ≤ fork → ∀ s, S s s)
    -- Applying the expected withdrawals takes `state` to `after`.
    (computed : Consensus.applyExpectedWithdrawals state capella expected = .ok after) :
    -- `S` relates `state` to `after`.
    S state after := by
  unfold Consensus.applyExpectedWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, finished, sweptOk,
    last⟩ := computed
  have one : R state applied := by
    unfold applyWithdrawals at appliedOk
    rw [← Array.foldlM_toList] at appliedOk
    exact foldlM_ok_invariant (R state)
      (fun _ _ _ prior ok => trans prior (withdraw ok)) (refl state) appliedOk
  have queued : R indexed recorded := by
    rcases recordExpectedWithdrawals_ok recordedOk with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact trans (setPayload _ _) (setBuilders _ _)
    · exact refl _
  have partials : ∀ kept : BeaconState preset fork,
      S kept (if electra : .pectra ≤ fork then
        updatePendingPartialWithdrawals kept electra expected.processedPartialWithdrawalsCount
      else kept) := by
    intro kept
    split
    · exact dropPartials _ _
    · exact beforeElectra ‹_› _
  have swept : ∀ kept : BeaconState preset fork,
      (if gloas : .glamsterdam ≤ fork then
        Consensus.updateNextWithdrawalBuilderIndex kept gloas expected.processedBuildersSweepCount
      else pure kept) = .ok finished → R kept finished := by
    intro kept ok
    split at ok
    · exact EpochFrameLaws.updateNextWithdrawalBuilderIndex_of refl setBuilderIndex ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ refl _
  exact beforePartials
    (trans one (trans (EpochFrameLaws.updateNextWithdrawalIndex_of refl setIndex indexedOk)
      queued))
    (afterPartials (partials _) (trans (swept _ sweptOk)
      (EpochFrameLaws.updateNextWithdrawalValidatorIndex_of setValidatorIndex last)))

/-- A reflexive, transitive relation holds across the expected withdrawals. -/
theorem applyExpectedWithdrawals_of_updates
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- Each single withdrawal relates its states.
    (withdraw : ∀ {s t} {w : Withdrawal}, applyWithdrawal s w = .ok t → R s t)
    -- Each write of the next withdrawal index relates its states.
    (setIndex : ∀ (s : BeaconState preset fork) value,
      R s { s with nextWithdrawalIndex := value })
    -- Each write of a start of the sweep of validators inside the registry relates its states.
    (setValidatorIndex : ∀ (s : BeaconState preset fork) (value : ValidatorIndex),
      value.toNat < s.validators.data.size →
      R s { s with nextWithdrawalValidatorIndex := fun _ => value })
    -- From Gloas, each write of a start of the sweep of builders inside their registry does.
    (setBuilderIndex : ∀ (s : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
      (value : BuilderIndex), value.toNat < (s.builders gloas).data.size →
      R s { s with nextWithdrawalBuilderIndex := fun _ => value })
    -- Each write of the expected withdrawals of the payload relates its states.
    (setPayload : ∀ (s : BeaconState preset fork) value,
      R s { s with payloadExpectedWithdrawals := value })
    -- Each write of the builder withdrawal queue relates its states.
    (setBuilders : ∀ (s : BeaconState preset fork) value,
      R s { s with builderPendingWithdrawals := value })
    -- From Electra, each update of the queue of partial withdrawals relates its states.
    (dropPartials : ∀ (s : BeaconState preset fork) (electra : .pectra ≤ fork) count,
      R s (updatePendingPartialWithdrawals s electra count))
    -- The fork is Capella or later, with some expected withdrawals.
    {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    -- The expected withdrawals take `state` to `after`.
    (computed : Consensus.applyExpectedWithdrawals state capella expected = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after :=
  applyExpectedWithdrawals_of_partialUpdate R R refl trans trans trans withdraw setIndex
    setValidatorIndex setBuilderIndex setPayload setBuilders
    (fun s electra => dropPartials s electra _)
    (fun _ => refl) computed

/-- A relation preserved by individual withdrawals and bookkeeping setters holds across the step. -/
theorem applyExpectedWithdrawals_of_setters
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- Each single withdrawal relates its states.
    (withdraw : ∀ {s t} {w : Withdrawal}, applyWithdrawal s w = .ok t → R s t)
    -- Each write of the next withdrawal index relates its states.
    (setIndex : ∀ (s : BeaconState preset fork) value,
      R s { s with nextWithdrawalIndex := value })
    -- Each write of the start of the sweep of validators relates its states.
    (setValidatorIndex : ∀ (s : BeaconState preset fork) value,
      R s { s with nextWithdrawalValidatorIndex := value })
    -- Each write of the start of the sweep of builders relates its states.
    (setBuilderIndex : ∀ (s : BeaconState preset fork) value,
      R s { s with nextWithdrawalBuilderIndex := value })
    -- Each write of the expected withdrawals of the payload relates its states.
    (setPayload : ∀ (s : BeaconState preset fork) value,
      R s { s with payloadExpectedWithdrawals := value })
    -- Each write of the builder withdrawal queue relates its states.
    (setBuilders : ∀ (s : BeaconState preset fork) value,
      R s { s with builderPendingWithdrawals := value })
    -- Each write of the queue of partial withdrawals relates its states.
    (setPartials : ∀ (s : BeaconState preset fork) value,
      R s { s with pendingPartialWithdrawals := value })
    -- The fork is Capella or later, with some expected withdrawals.
    {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    -- The expected withdrawals take `state` to `after`.
    (computed : Consensus.applyExpectedWithdrawals state capella expected = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after :=
  applyExpectedWithdrawals_of_updates R refl trans withdraw setIndex
    (fun s _ _ => setValidatorIndex s _) (fun s _ _ _ => setBuilderIndex s _) setPayload
    setBuilders (fun s _ _ => setPartials s _) computed

/-- A reflexive, transitive relation holds across the expected withdrawals. -/
theorem applyExpectedWithdrawals_of
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- Each single withdrawal relates its states.
    (withdraw : ∀ {s t} {w : Withdrawal}, applyWithdrawal s w = .ok t → R s t)
    -- Each block frame that keeps the registry relates its states.
    (keep : ∀ {s t : BeaconState preset fork}, BlockFrame s t → t.validators = s.validators →
      R s t)
    -- The fork is Capella or later, with some expected withdrawals.
    {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    -- The expected withdrawals take `state` to `after`.
    (computed : Consensus.applyExpectedWithdrawals state capella expected = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  refine applyExpectedWithdrawals_of_updates R refl trans withdraw ?_
    (fun s _ inside => keep (frame_setSweepStart s inside) rfl)
    (fun s _ _ inside => keep (frame_setBuilderSweepStart s inside) rfl) ?_ ?_
    (fun s electra count => keep (frame_updatePendingPartialWithdrawals s electra count) rfl)
    computed
  all_goals exact fun _ _ => keep (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl

namespace EpochFrameLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochFrameLaws R)
  (keep : ∀ {state after : BeaconState preset fork}, BlockFrame state after →
    after.validators = state.validators → R state after)

include laws keep

theorem applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : Consensus.applyExpectedWithdrawals state capella expected = .ok after) :
    R state after :=
  applyExpectedWithdrawals_of R laws.refl laws.trans (fun ok => laws.applyWithdrawal keep ok)
    keep computed

theorem processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : Consensus.processWithdrawals state capella payload = .ok after) :
    R state after :=
  processWithdrawals_of R (laws.refl _) (fun _ => laws.applyExpectedWithdrawals keep) computed

end EpochFrameLaws

theorem frame_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.processDeposit (fun frame _ => frame) computed

/-- A request of a partial withdrawal by a validator of the registry forms a block frame. -/
theorem frame_requestPartialWithdrawal {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {validator : Validator} {amount owed : Gwei}
    (inside : index.toNat < state.validators.data.size)
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.requestPartialWithdrawal (fun frame _ => frame) inside computed

theorem frame_processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.processWithdrawalRequest (fun frame _ => frame) computed

theorem frame_processVoluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.processVoluntaryExitRequest computed

theorem frame_queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.queueExcessActiveBalance (fun frame _ => frame) computed

/-- Compounding credentials keep the epochs, and the excess balance moves to the deposit queue. -/
theorem frame_switchToCompoundingValidator {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.switchToCompoundingValidator (fun frame _ => frame) computed

/-- The source of a consolidation exits, and may withdraw a checked delay later.

The source must be the validator at its index, so that it keeps its effective balance. -/
theorem frame_queueConsolidation {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.queueConsolidation (fun frame _ => frame) found computed

theorem frame_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.processConsolidationRequest (fun frame _ => frame) computed

theorem frame_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.processExecutionRequests (fun frame _ => frame) computed

/-! ## Withdrawals -/

theorem frame_applyWithdrawal {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) : BlockFrame state after :=
  blockEpochFrameLaws.applyWithdrawal (fun frame _ => frame) computed

theorem frame_updateNextWithdrawalIndex {withdrawals : Array Withdrawal}
    (computed : updateNextWithdrawalIndex state withdrawals = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.updateNextWithdrawalIndex (fun frame _ => frame) computed

theorem frame_updateNextWithdrawalValidatorIndex {capella : .shapella ≤ fork}
    {withdrawals : Array Withdrawal}
    (computed : updateNextWithdrawalValidatorIndex state capella withdrawals = .ok after) :
    BlockFrame state after :=
  EpochFrameLaws.updateNextWithdrawalValidatorIndex (fun frame _ => frame) computed

theorem frame_updateNextWithdrawalBuilderIndex {gloas : .glamsterdam ≤ fork} {count : UInt64}
    (computed : updateNextWithdrawalBuilderIndex state gloas count = .ok after) :
    BlockFrame state after :=
  EpochFrameLaws.updateNextWithdrawalBuilderIndex (fun frame _ => frame) computed

theorem frame_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.applyExpectedWithdrawals (fun frame _ => frame) computed

theorem frame_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) : BlockFrame state after :=
  blockEpochFrameLaws.processWithdrawals (fun frame _ => frame) computed

theorem frame_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.processBlsToExecutionChange computed

/-! ## The parent payload and the execution part of a block -/

theorem frame_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    BlockFrame state after := by
  have keys := processBuilderDepositRequest_builderKeys computed
  obtain ⟨_, rfl, grows⟩ := processBuilderDepositRequest_grows computed
  exact (frame_setBuilders state _ (fun _ => grows) keys).trans
    (BlockFrame.of_validators ⟨rfl, rfl⟩)

/-- A builder exit keeps the PQ registrations free of two equal keys and of two equal owners.

It drops the registration of the key of the builder, if it has one. -/
theorem initiateBuilderExit_pqRegistrationsDistinct {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} (computed : initiateBuilderExit config state gloas index = .ok after)
    (heze : .hegota ≤ fork ∧ fork < .pq) (held : PqRegistrationsDistinct state heze) :
    PqRegistrationsDistinct after heze := by
  simp only [initiateBuilderExit, bind_ok_iff] at computed
  obtain ⟨_, _, _, _, set⟩ := computed
  obtain ⟨_, rfl⟩ := setBuilder_ok set
  exact ⟨held.1, held.2.1, removeBuilderPqRegistration_nodup held.2.2.1,
    removeBuilderPqRegistration_nodup held.2.2.2⟩

theorem frame_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BlockFrame state after := by
  have grows := processBuilderExitRequest_buildersGrow computed
  have keys := processBuilderExitRequest_builderKeys computed
  -- An exit drops the PQ registration of the key of the builder, if it has one.
  have kept : ∀ heze, PqRegistrationsDistinct state heze → PqRegistrationsDistinct after heze := by
    rcases processBuilderExitRequest_cases computed with rfl | ⟨_, -, -, -, -, exited⟩
    · exact fun _ => id
    · exact initiateBuilderExit_pqRegistrationsDistinct exited
  obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders computed
  exact (frame_setBuilders state _ (fun _ => grows) keys).trans
    (BlockFrame.of_validators ⟨rfl, rfl⟩ (pqRegistrations := fun heze held => kept heze held))

theorem frame_settleParentPayment {gloas : .glamsterdam ≤ fork}
    (computed : settleParentPayment state gloas = .ok after) : BlockFrame state after := by
  rw [settleParentPayment_eq computed]
  exact BlockFrame.of_validators ⟨rfl, rfl⟩

/-- A relation holds across the parent payload when it holds across each validator request. -/
theorem processParentExecutionPayload_step_of
    -- `step` is a relation between two states.
    (step : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ state, step state state)
    -- The relation is transitive.
    (trans : ∀ {first second third}, step first second → step second third → step first third)
    -- Each block frame that keeps the registry relates its states.
    (keep : ∀ {state after}, BlockFrame state after → after.validators = state.validators →
      step state after)
    -- From Electra, each withdrawal request relates its states.
    (withdrawal : ∀ {state after} {electra : .pectra ≤ fork} {request : WithdrawalRequest},
      processWithdrawalRequest config state electra request = .ok after → step state after)
    -- From Electra, each consolidation request relates its states.
    (consolidation : ∀ {state after} {electra : .pectra ≤ fork} {request : ConsolidationRequest},
      processConsolidationRequest config state electra request = .ok after → step state after)
    -- From PQ, each voluntary exit request relates its states.
    (voluntaryExit : ∀ {state after} {pq : .pq ≤ fork} {request : VoluntaryExitRequest},
      processVoluntaryExitRequest config state pq request = .ok after → step state after)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    -- The payload of the parent, as the body names it, takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The relation holds from `state` to `after`.
    step state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, registeredOk, requestedOk,
      -, rfl⟩
  · exact refl _
  -- The other steps pay the builder, queue the deposits and serve the builders.
  --
  -- They also record the PQ registrations and the payload.
  · exact trans (keep (frame_settleParentPayment settledOk)
        (by rw [settleParentPayment_eq settledOk])) <|
      trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => keep
        (frame_processDepositRequest ok) (validators_processDepositRequest ok)) depositsOk) <|
      trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => withdrawal ok) withdrawalsOk) <|
      trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => consolidation ok)
        consolidationsOk) <|
      trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => keep
        (frame_processBuilderDepositRequest ok)
        (by obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; rfl)) buildersOk) <|
      trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => keep
        (frame_processBuilderExitRequest ok)
        (by obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok; rfl)) exitsOk) <|
      trans (keep (state := exited) (after := { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations })
        (BlockFrame.of_validators ⟨rfl, rfl⟩ (pqRegistrations := fun _ =>
          processParentPqRegistrations_distinct registeredOk))
        rfl) <|
      trans (processParentVoluntaryExits_rel step refl trans voluntaryExit requestedOk)
        (keep (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl)

theorem frame_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BlockFrame state after :=
  processParentExecutionPayload_step_of BlockFrame BlockFrame.refl BlockFrame.trans
    (fun frame _ => frame) frame_processWithdrawalRequest frame_processConsolidationRequest
    frame_processVoluntaryExitRequest computed

theorem frame_processExecutionPayloadBid {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    BlockFrame state after := by
  obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq computed
  exact BlockFrame.of_validators ⟨rfl, rfl⟩

/-- The execution part preserves a relation when withdrawals and registry-preserving frames do. -/
theorem processBlockExecution_step_of
    -- `step` is a relation between two states.
    (step : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ state, step state state)
    -- The relation is transitive.
    (trans : ∀ {first second third}, step first second → step second third → step first third)
    -- Each block frame that keeps the registry relates its states.
    (keep : ∀ {state after}, BlockFrame state after → after.validators = state.validators →
      step state after)
    -- From Capella, each pass of withdrawals relates its states.
    (withdrawals : ∀ {state after} {capella : .shapella ≤ fork}
      {payload : Until .glamsterdam fork (ExecutionPayload preset fork)},
      processWithdrawals state capella payload = .ok after → step state after)
    -- The fork is Bellatrix or later.
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    -- The execution part of the body takes `state` to `after`.
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    -- The relation holds from `state` to `after`.
    step state after :=
  processBlockExecution_of_writes step (refl _) trans withdrawals
    (fun _ _ => keep (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl) computed

theorem frame_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    BlockFrame state after :=
  processBlockExecution_step_of BlockFrame BlockFrame.refl BlockFrame.trans
    (fun frame _ => frame) frame_processWithdrawals computed

/-! ## The sync aggregate -/

theorem frame_applySyncReward {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    (computed : applySyncReward reward proposerReward proposer state member = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.applySyncReward computed

theorem frame_processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.processSyncAggregate computed

/-! ## Blocks -/

/-- A relation preserved by each credential change holds across those of a block. -/
theorem processBlsToExecutionChanges_step_of
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    -- Each credential change relates its states.
    (change : ∀ {s t} {signed : SignedBLSToExecutionChange},
      processBlsToExecutionChange config checks s signed = .ok t → R s t)
    {body : BeaconBlockBody preset fork}
    -- The credential changes of the body take `state` to `after`.
    (computed : processBlsToExecutionChanges config checks state body = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  unfold processBlsToExecutionChanges at computed
  rw [← Array.foldlM_toList] at computed
  exact foldlM_ok_rel R refl trans (fun _ _ _ ok => change ok) computed

/-- The deposits, exits and credential changes before execution requests preserve the relation. -/
theorem processOperations_depositsExitsChanges_of
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    -- Before Heze, each deposit relates its states.
    (deposit : ∀ {s t} {before : fork < .hegota} {deposit : Deposit},
      processDeposit config checks before s deposit = .ok t → R s t)
    -- Each voluntary exit relates its states.
    (exit : ∀ {s t} {signed : SignedVoluntaryExit},
      processVoluntaryExit config checks s signed = .ok t → R s t)
    -- Each credential change relates its states.
    (change : ∀ {s t} {signed : SignedBLSToExecutionChange},
      processBlsToExecutionChange config checks s signed = .ok t → R s t)
    -- A block body before Heze, and the states between its folds.
    {body : BeaconBlockBody preset fork} {before : fork < .hegota}
    {deposited exited : BeaconState preset fork}
    -- The deposits of the body take `state` to `deposited`.
    (depositedOk : (body.deposits before).data.toList.foldlM
      (processDeposit config checks before) state = .ok deposited)
    -- The voluntary exits take `deposited` to `exited`.
    (exitedOk : body.exits.toList.foldlM
      (processVoluntaryExit config checks) deposited = .ok exited)
    -- The credential changes take `exited` to `after`.
    (changedOk : processBlsToExecutionChanges config checks exited body = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after :=
  trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => deposit ok) depositedOk)
    (trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => exit ok) exitedOk)
      (processBlsToExecutionChanges_step_of R refl trans change changedOk))

/-- Before Gloas, block operations check the deposit count and run the operation folds in order. -/
theorem processOperations_preGloas_folds
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The operations of the body take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) :
    -- The fork is then before Heze.
    let before : fork < .hegota := Nat.lt_trans early (by decide)
    -- The states between the folds exist.
    ∃ expected proposers slashings attested deposited exited changed,
      -- The state expects `expected` deposits.
      expectedDepositCount state before = .ok expected ∧
      -- The body holds that many deposits.
      (body.deposits before).data.size = expected ∧
      -- The proposer slashings take `state` to `proposers`.
      body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks) state =
        .ok proposers ∧
      -- The attester slashings take `proposers` to `slashings`.
      body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks) proposers =
        .ok slashings ∧
      -- The attestations, which read the parent slot, take `slashings` to `attested`.
      body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
        slashings = .ok attested ∧
      -- The deposits take `attested` to `deposited`.
      (body.deposits before).data.toList.foldlM (processDeposit config checks before) attested =
        .ok deposited ∧
      -- The voluntary exits take `deposited` to `exited`.
      body.exits.toList.foldlM (processVoluntaryExit config checks) deposited =
        .ok exited ∧
      -- The credential changes take `exited` to `changed`.
      processBlsToExecutionChanges config checks exited body = .ok changed ∧
      -- From Electra the requests take `changed` to `after`, and before it `changed` is `after`.
      (if electra : .pectra ≤ fork then
        processExecutionRequests config changed body ⟨electra, early⟩
      else pure changed) = .ok after := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  simp only [processOperations, notGloas, ↓reduceDIte, bind_ok_iff, ensure_ok_iff,
    ← Array.foldlM_toList] at computed
  obtain ⟨expected, countOk, _, counted, proposers, proposersOk, slashings, slashingsOk,
    attested, attestedOk, deposited, depositedOk, exited, exitedOk, changed, changedOk,
    requestsOk⟩ := computed
  exact ⟨expected, proposers, slashings, attested, deposited, exited, changed, countOk,
    counted, proposersOk, slashingsOk, attestedOk, depositedOk, exitedOk, changedOk, requestsOk⟩

/-- The operations of a block run three folds in order, then a step of the relation. -/
theorem processOperations_folds_of
    -- `step` is a relation between two states.
    (step : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ state, step state state)
    -- The relation is transitive.
    (trans : ∀ {first second third}, step first second → step second third → step first third)
    -- Each deposit before Heze relates its states; the operations run deposits before Gloas.
    (deposit : ∀ {state after} {before : fork < .hegota} {deposit : Deposit},
      processDeposit config checks before state deposit = .ok after → step state after)
    -- Each voluntary exit relates its states, and the exits run at every fork.
    (exit : ∀ {state after} {signed : SignedVoluntaryExit},
      processVoluntaryExit config checks state signed = .ok after → step state after)
    -- Each credential change relates its states, and the credential changes run from Capella.
    (change : ∀ {state after} {signed : SignedBLSToExecutionChange},
      processBlsToExecutionChange config checks state signed = .ok after → step state after)
    -- From Electra and before Gloas, the execution requests of each body relate their states.
    (requests : ∀ {state after} {body : BeaconBlockBody preset fork}
      {electra : .pectra ≤ fork ∧ fork < .glamsterdam},
      processExecutionRequests config state body electra = .ok after → step state after)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The operations of the body, read with the parent slot `parentSlot`, take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) :
    -- The states between the folds exist.
    ∃ proposersDone slashingsDone attested,
      -- The proposer slashings take `state` to `proposersDone`.
      body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks) state =
        .ok proposersDone ∧
      -- The attester slashings take `proposersDone` to `slashingsDone`.
      body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposersDone = .ok slashingsDone ∧
      -- The attestations, which read the parent slot, take `slashingsDone` to `attested`.
      body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
        slashingsDone = .ok attested ∧
      -- The rest of the operations, from `attested` to `after`, form a step of the relation.
      step attested after := by
  have folds {α : Type} {f : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ s x t, f s x = .ok t → step s t) {items : List α} {s t : BeaconState preset fork}
      (ok : items.foldlM f s = .ok t) : step s t :=
    foldlM_ok_rel step refl trans each ok
  by_cases gloas : .glamsterdam ≤ fork
  · rw [processOperations, dite_eq_left gloas] at computed
    obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    refine ⟨_, _, _, run.proposerSlashedOk, run.attesterSlashedOk, run.attestedOk, ?_⟩
    exact trans (folds (fun _ _ _ ok => exit ok) run.exitedOk)
      (folds (fun _ _ _ ok => change ok) run.changedOk)
  obtain ⟨_, _, _, _, _, _, changed, _, _, proposersOk, attestersOk, attestedOk,
    depositedOk, exitsOk, changesOk, requestsOk⟩ :=
    processOperations_preGloas_folds (Nat.lt_of_not_le gloas) computed
  -- The execution requests run from Electra.
  have requested : step changed after := by
    split at requestsOk
    · exact requests requestsOk
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ refl _
  refine ⟨_, _, _, proposersOk, attestersOk, attestedOk, ?_⟩
  exact trans (processOperations_depositsExitsChanges_of step refl trans deposit exit change
    depositedOk exitsOk changesOk) requested

/-- The operations of a block run three folds in order, then a block frame. -/
theorem processOperations_folds {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The operations of the body, read with the parent slot `parentSlot`, take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) :
    -- The states between the folds exist.
    ∃ proposersDone slashingsDone attested,
      -- The proposer slashings take `state` to `proposersDone`.
      body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks) state =
        .ok proposersDone ∧
      -- The attester slashings take `proposersDone` to `slashingsDone`.
      body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposersDone = .ok slashingsDone ∧
      -- The attestations take `slashingsDone` to `attested`.
      body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
        slashingsDone = .ok attested ∧
      -- The rest of the operations, from `attested` to `after`, form a block frame.
      BlockFrame attested after :=
  processOperations_folds_of BlockFrame BlockFrame.refl BlockFrame.trans
    frame_processDeposit frame_processVoluntaryExit frame_processBlsToExecutionChange
    frame_processExecutionRequests computed

/-- The operations relate their states under a relation, apart from the deposits and requests. -/
theorem processOperations_cut_of
    -- `step` is a relation between two states.
    (step : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ state, step state state)
    -- The relation is transitive.
    (trans : ∀ {first second third}, step first second → step second third → step first third)
    -- Each proposer slashing relates its states.
    (proposer : ∀ {state after} {slashing : ProposerSlashing _},
      processProposerSlashing config checks state slashing = .ok after → step state after)
    -- Each attester slashing relates its states.
    (attester : ∀ {state after} {slashing : AttesterSlashing preset fork},
      processAttesterSlashing config checks state slashing = .ok after → step state after)
    -- Each attestation relates its states.
    (attestation : ∀ {state after} {parentSlot : Slot} {attestation : Attestation preset fork},
      processAttestation config checks state parentSlot attestation = .ok after →
        step state after)
    -- Each voluntary exit relates its states.
    (exit : ∀ {state after} {signed : SignedVoluntaryExit},
      processVoluntaryExit config checks state signed = .ok after → step state after)
    -- Each credential change relates its states.
    (change : ∀ {state after} {signed : SignedBLSToExecutionChange},
      processBlsToExecutionChange config checks state signed = .ok after → step state after)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The operations of the body, read with the parent slot `parentSlot`, take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) :
    -- Either the fork is Gloas or later, with no deposits or requests, and the relation holds.
    (.glamsterdam ≤ fork ∧ step state after) ∨
      -- Or the fork is before Gloas, and three states split the operations.
      ∃ (early : ¬ .glamsterdam ≤ fork) (attested deposited changed : BeaconState preset fork),
        -- The slashings and the attestations relate `state` to `attested`.
        step state attested ∧
        -- The deposits of the block take `attested` to `deposited`.
        (body.deposits (Nat.lt_trans (Nat.lt_of_not_le early) (by decide))).data.toList.foldlM
          (processDeposit config checks (Nat.lt_trans (Nat.lt_of_not_le early) (by decide)))
          attested = .ok deposited ∧
        -- The exits and the credential changes relate `deposited` to `changed`.
        step deposited changed ∧
        -- From Electra the requests take `changed` to `after`; before, `after` is `changed`.
        (if electra : .pectra ≤ fork then
            processExecutionRequests config changed body ⟨electra, Nat.lt_of_not_le early⟩
          else (pure changed : Except TransitionError _)) = .ok after := by
  have folded {α : Type} {apply : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ {s t} {x : α}, apply s x = .ok t → step s t) {items : List α}
      {s t : BeaconState preset fork} (ok : items.foldlM apply s = .ok t) : step s t :=
    foldlM_ok_rel step refl trans (fun _ _ _ one => each one) ok
  by_cases gloas : .glamsterdam ≤ fork
  · rw [processOperations, dite_eq_left gloas] at computed
    obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    exact .inl ⟨gloas, trans (folded proposer run.proposerSlashedOk) <|
      trans (folded attester run.attesterSlashedOk) <|
      trans (folded attestation run.attestedOk) <|
      trans (folded exit run.exitedOk) (folded change run.changedOk)⟩
  obtain ⟨_, _, _, _, _, exited, changed, _, _, proposersOk, attestersOk, attestedOk,
    depositedOk, exitsOk, changesOk, requestsOk⟩ :=
    processOperations_preGloas_folds (Nat.lt_of_not_le gloas) computed
  have changes : step exited changed :=
    processBlsToExecutionChanges_step_of step refl trans change changesOk
  exact .inr ⟨gloas, _, _, _, trans (folded proposer proposersOk) <|
    trans (folded attester attestersOk) (folded attestation attestedOk), depositedOk,
    trans (folded exit exitsOk) changes, requestsOk⟩

/-- The operations of a block are a step, its attestations in order, then a block frame. -/
theorem processOperations_split_of
    -- `step` is a relation between two states.
    (step : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ state, step state state)
    -- The relation is transitive.
    (trans : ∀ {first second third}, step first second → step second third → step first third)
    -- Each proposer slashing relates its states.
    (proposer : ∀ {state after} {slashing : ProposerSlashing _},
      processProposerSlashing config checks state slashing = .ok after → step state after)
    -- Each attester slashing relates its states.
    (attester : ∀ {state after} {slashing : AttesterSlashing preset fork},
      processAttesterSlashing config checks state slashing = .ok after → step state after)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The operations of the body take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) :
    -- The slashings, which run before the attestations, relate `state` to `first`.
    ∃ first last, step state first ∧
      -- The attestations take `first` to `last`.
      body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
        -- The rest of the operations, from `last` to `after`, form a block frame.
        first = .ok last ∧ BlockFrame last after := by
  obtain ⟨_, first, last, proposersOk, attestersOk, attestedOk, tail⟩ :=
    processOperations_folds computed
  exact ⟨first, last,
    trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => proposer ok) proposersOk)
      (foldlM_ok_rel step refl trans (fun _ _ _ ok => attester ok) attestersOk),
    attestedOk, tail⟩

/-- The operations of a block are a block frame, its attestations in order, then a block frame. -/
theorem processOperations_split {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    ∃ first last, BlockFrame state first ∧
      body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
        first = .ok last ∧ BlockFrame last after :=
  processOperations_split_of BlockFrame BlockFrame.refl BlockFrame.trans
    frame_processProposerSlashing frame_processAttesterSlashing computed

/-- The state at which a block starts its operations, from the state before the block.

The equations are the steps that the block runs before its operations, at every fork. -/
def OperationsInput (config : Config) (checks : SignatureChecks) {fork : Fork}
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) (input : BeaconState preset fork) : Prop :=
  ∃ parented headed executed revealed : BeaconState preset fork,
    -- From Gloas the payload of the parent comes first.
    (if gloas : .glamsterdam ≤ fork then
        processParentExecutionPayload config checks before gloas block.body
      else pure before) = .ok parented ∧
    -- At every fork the header follows.
    processBlockHeader parented block = .ok headed ∧
    -- From Bellatrix the execution part comes next.
    (if bellatrix : .bellatrix ≤ fork then
        processBlockExecution config checks engine headed block.body bellatrix
      else pure headed) = .ok executed ∧
    -- At every fork the RANDAO reveal follows.
    processRandao config checks executed block.body = .ok revealed ∧
    -- The vote on the deposit contract comes last, before Heze.
    (if early : fork < .hegota then processEth1Data early revealed block.body
      else pure revealed) = .ok input

/-- A state at which a block starts its operations is the result of the steps before them.

Each state that those steps reach comes with the step that gives it. -/
theorem OperationsInput.exists_run {engine : ExecutionEngine preset fork}
    {state input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input) :
    ∃ run : StateBeforeOperationsRun config checks engine state block, input = run.result := by
  obtain ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk,
    eth1Ok⟩ := started
  apply stateBeforeOperations_ok
  simp only [stateBeforeOperations, bind_ok_iff]
  exact ⟨parented, paidOk, headed, headerOk, executed, executionOk, revealed, randaoOk, eth1Ok⟩

/-- The steps before the operations of a block reach one state. -/
theorem OperationsInput.unique {engine : ExecutionEngine preset fork}
    {state one two : BeaconState preset fork} {block : BeaconBlock preset fork}
    (first : OperationsInput config checks engine state block one)
    (second : OperationsInput config checks engine state block two) : one = two := by
  obtain ⟨oneRun, rfl⟩ := first.exists_run
  obtain ⟨twoRun, rfl⟩ := second.exists_run
  -- The steps are a function of the state and the block, so both runs give one result.
  exact Except.ok.inj ((stateBeforeOperations_eq_result oneRun).symm.trans
    (stateBeforeOperations_eq_result twoRun))

/-- Given a run, its result is a state at which the block starts its operations. -/
theorem OperationsInput.of_run {engine : ExecutionEngine preset fork}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    (run : StateBeforeOperationsRun config checks engine state block) :
    OperationsInput config checks engine state block run.result := by
  have computed := stateBeforeOperations_eq_result run
  simp only [stateBeforeOperations, bind_ok_iff] at computed
  obtain ⟨parented, paidOk, headed, headerOk, executed, executionOk, revealed, randaoOk,
    eth1Ok⟩ := computed
  exact ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk, eth1Ok⟩

/-- A state that a block reaches when the steps before its attester slashing at a position succeed.

Those steps are the ones before its operations, its proposer slashings and earlier attester ones.

It holds only when those steps succeed, and it does not read the count checks of the operations.

The block need not have an attester slashing at the position. -/
def SlashingTurn (config : Config) (checks : SignatureChecks) {fork : Fork}
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) (j : Nat) (turn : BeaconState preset fork) : Prop :=
  ∃ input proposed, OperationsInput config checks engine state block input ∧
    block.body.proposerSlashings.data.foldlM (processProposerSlashing config checks) input =
      .ok proposed ∧
    -- When the block has at most `j` attester slashings, that fold runs all of them.
    (block.body.attesterSlashings.data.toList.take j).foldlM
      (processAttesterSlashing config checks) proposed = .ok turn

/-- The steps of a block before its operations are a step of the relation. -/
theorem OperationsInput.step_of
    -- `step` is a relation between two states.
    (step : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ state, step state state)
    -- The relation is transitive.
    (trans : ∀ {first second third}, step first second → step second third → step first third)
    {engine : ExecutionEngine preset fork} {state input : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- From Gloas, the payload of the parent that the block names relates its states.
    (paid : ∀ {state after} (gloas : .glamsterdam ≤ fork),
      processParentExecutionPayload config checks state gloas block.body = .ok after →
        step state after)
    -- The header of the block relates its states.
    (header : ∀ {state after}, processBlockHeader state block = .ok after → step state after)
    -- From Bellatrix, the execution part of the block relates its states.
    (execution : ∀ {state after} (bellatrix : .bellatrix ≤ fork),
      processBlockExecution config checks engine state block.body bellatrix = .ok after →
        step state after)
    -- The RANDAO reveal of the block relates its states.
    (randao : ∀ {state after},
      processRandao config checks state block.body = .ok after → step state after)
    -- Before Heze, the vote on the deposit contract relates its states.
    (eth1 : ∀ {state after} (before : fork < .hegota),
      processEth1Data before state block.body = .ok after → step state after)
    -- From `state`, the block starts its operations at `input`.
    (started : OperationsInput config checks engine state block input) :
    -- The relation holds from `state` to `input`.
    step state input := by
  obtain ⟨run, rfl⟩ := started.exists_run
  -- From Gloas the payload of the parent runs before the header.
  have paidStep : step state run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact paid gloas (run.parentedOk gloas)
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact refl _
  -- From Bellatrix the execution part runs between the header and the RANDAO reveal.
  have executionStep : step run.headed run.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact execution bellatrix (run.executedOk bellatrix)
    · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
      exact refl _
  -- Heze drops the vote on the deposit contract.
  have eth1Step : step run.revealed run.voted := by
    by_cases early : fork < .hegota
    · exact eth1 early (run.votedOk early)
    · rw [run.votedSkipped (Nat.le_of_not_lt early)]
      exact refl _
  exact trans paidStep <| trans (header run.headedOk) <|
    trans executionStep <| trans (randao run.revealedOk) eth1Step

/-- The steps of a block before its operations are a block frame. -/
theorem frame_operationsInput {engine : ExecutionEngine preset fork}
    {state input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input) :
    BlockFrame state input :=
  started.step_of BlockFrame BlockFrame.refl BlockFrame.trans
    (fun _ ok => frame_processParentExecutionPayload ok) frame_processBlockHeader
    (fun _ ok => frame_processBlockExecution ok) frame_processRandao
    (fun _ ok => frame_processEth1Data ok)

/-- From Gloas the parent payload keeps the size of the registry: its requests add no validator. -/
theorem processParentExecutionPayload_validators_size {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (paid : processParentExecutionPayload config checks state gloas body = .ok after) :
    after.validators.data.size = state.validators.data.size :=
  processParentExecutionPayload_step_of
    (fun a b => b.validators.data.size = a.validators.data.size) (fun _ => rfl)
    (fun one two => two.trans one) (fun _ same => by rw [same])
    (fun ok => (sameSizes_processWithdrawalRequest ok).1)
    (fun ok => (sameSizes_processConsolidationRequest ok).1)
    (fun ok => (sameSizes_processVoluntaryExitRequest ok).1) paid

/-- The steps of a block before its operations keep the size of the registry.

From Gloas they include the parent payload, whose requests add no validator. -/
theorem OperationsInput.validators_size_eq {engine : ExecutionEngine preset fork}
    {state input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input) :
    input.validators.data.size = state.validators.data.size :=
  started.step_of (fun a b => b.validators.data.size = a.validators.data.size) (fun _ => rfl)
    (fun one two => two.trans one)
    (fun _ paid => processParentExecutionPayload_validators_size paid)
    (fun ok => (sameSizes_processBlockHeader ok).1)
    (fun _ ok => processBlockExecution_step_of
      (fun a b => b.validators.data.size = a.validators.data.size) (fun _ => rfl)
      (fun one two => two.trans one) (fun _ same => by rw [same])
      (fun ok => (sameSizes_processWithdrawals ok).1) ok)
    (fun ok => (sameSizes_processRandao ok).1)
    (fun _ ok => (sameSizes_processEth1Data ok).1)

/-- What a block gives: the run of the steps before its operations, then each later state.

Each later state comes with the fact of the step that gives it. -/
structure BlockRun (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) where
  /-- The run of the steps before the operations, from the state before the block. -/
  input : StateBeforeOperationsRun config checks engine state block
  /-- The state after the operations. -/
  operated : BeaconState preset fork
  /-- At every fork, the operations succeed from the state after the steps before them. -/
  operatedOk :
    -- They read the slot of the parent from the latest block header before the block.
    processOperations config checks input.result block.body state.latestBlockHeader.slot =
      .ok operated
  /-- The last state: after the sync aggregate from Altair to Heze, else after the operations. -/
  synced : BeaconState preset fork
  /-- From Altair to Heze, the sync aggregate succeeds from the state after the operations. -/
  syncedOk : ∀ altair : .altair ≤ fork ∧ fork < .pq,
    processSyncAggregate config checks operated altair (block.body.syncAggregate altair) =
      .ok synced
  /-- Before Altair and from PQ no sync aggregate runs, and the last state is the operated one. -/
  syncedBefore : ¬(.altair ≤ fork ∧ fork < .pq) → synced = operated

/-- The state after a block: the state after the sync aggregate, if one runs. -/
abbrev BlockRun.result {block : BeaconBlock preset fork}
    (run : BlockRun config checks engine state block) : BeaconState preset fork :=
  -- From Altair the sync aggregate gives it, and before Altair the operations do.
  run.synced

/-- Before Altair, the result of a run is the state after the operations. -/
theorem BlockRun.result_of_lt_altair {block : BeaconBlock preset fork}
    (run : BlockRun config checks engine state block) (before : fork < .altair) :
    run.result = run.operated :=
  run.syncedBefore fun altair => absurd altair.1 (Nat.not_le_of_lt before)

/-- From PQ, the result of a run is the state after the operations. -/
theorem BlockRun.result_of_pq_le {block : BeaconBlock preset fork}
    (run : BlockRun config checks engine state block) (pq : .pq ≤ fork) :
    run.result = run.operated :=
  run.syncedBefore fun altair => absurd pq (Nat.not_le_of_lt altair.2)

/-- From Bellatrix, the execution part of a block has a run, whose result is the state after it.

The RANDAO reveal succeeds from that result. -/
theorem BlockRun.exists_execution {block : BeaconBlock preset fork}
    (run : BlockRun config checks engine state block) (bellatrix : .bellatrix ≤ fork) :
    ∃ execution : BlockExecutionRun config checks engine run.input.headed block.body bellatrix,
      run.input.executed = execution.result ∧
      processRandao config checks execution.result block.body = .ok run.input.revealed := by
  obtain ⟨execution, executed⟩ := processBlockExecution_ok (run.input.executedOk bellatrix)
  -- The RANDAO reveal succeeds from the result of the run of the execution part.
  have revealedOk := run.input.revealedOk
  rw [executed] at revealedOk
  exact ⟨execution, executed, revealedOk⟩

/-- A successful block gives a run whose result is the state it returns.

The sync aggregate runs from Altair to Heze. -/
theorem processBlock_ok {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ run : BlockRun config checks engine state block, after = run.result := by
  -- A block is its Altair steps from Altair, and its earlier steps before.
  unfold processBlock at computed
  -- Split at the fork.
  split at computed
  · rename_i altair
    -- The Altair steps: the steps before the operations, the operations, the sync aggregate.
    unfold processBlockAltair at computed
    -- Name the state after each step.
    simp only [bind_ok_iff] at computed
    obtain ⟨_, startedOk, operated, operatedOk, syncedOk⟩ := computed
    obtain ⟨input, rfl⟩ := stateBeforeOperations_ok startedOk
    -- From Altair to Heze the sync aggregate runs, and gives the state after the block.
    exact ⟨⟨input, operated, operatedOk, after, fun _ => syncedOk,
      fun notSynced => absurd altair notSynced⟩, rfl⟩
  · rename_i altair
    -- Name the state after each step.
    simp only [bind_ok_iff] at computed
    obtain ⟨_, startedOk, operatedOk⟩ := computed
    obtain ⟨input, rfl⟩ := stateBeforeOperations_ok startedOk
    -- Before Altair the operations give the state after the block.
    exact ⟨⟨input, after, operatedOk, after, fun later => absurd later altair, fun _ => rfl⟩, rfl⟩

/-- Given a run, the block succeeds and returns the result of the run. -/
theorem processBlock_eq_result {block : BeaconBlock preset fork}
    (run : BlockRun config checks engine state block) :
    processBlock config checks engine state block = .ok run.result := by
  -- A block is its Altair steps from Altair, and its earlier steps before.
  unfold processBlock
  -- Split at the fork.
  split
  · rename_i altair
    -- Each step succeeds with the state that the run names.
    simp only [processBlockAltair, stateBeforeOperations_eq_result run.input, run.operatedOk,
      run.syncedOk altair, bind, Except.bind]
  · rename_i altair
    -- Before Altair and from PQ the result is the state after the operations.
    rw [show run.result = run.operated from run.syncedBefore altair]
    -- Each step succeeds with the state that the run names.
    simp only [stateBeforeOperations_eq_result run.input, run.operatedOk, bind, Except.bind]

/-- Given a run, the step after the operations gives its result.

That step is the sync aggregate from Altair to Heze, and at the other forks nothing. -/
theorem BlockRun.syncAggregate_ok {block : BeaconBlock preset fork}
    (run : BlockRun config checks engine state block) :
    (if altair : .altair ≤ fork ∧ fork < .pq then
        processSyncAggregate config checks run.operated altair (block.body.syncAggregate altair)
      else pure run.operated) = .ok run.result := by
  split
  · exact run.syncedOk _
  · rename_i altair
    -- Before Altair and from PQ the result is the state after the operations.
    rw [show run.result = run.operated from run.syncedBefore altair]
    rfl

/-- A block fails when one of its attester slashings fails at the state of the steps before it. -/
theorem processBlock_ne_ok_of_processAttesterSlashing {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {state turn : BeaconState preset fork} {block : BeaconBlock preset fork} {j : Nat}
    {slashing : AttesterSlashing preset fork}
    -- The steps before the slashing at the position succeed and reach a state.
    (turned : SlashingTurn config checks engine state block j turn)
    -- The attester slashing at position `j` of the block is `slashing`.
    (atJ : block.body.attesterSlashings.data.toList[j]? = some slashing)
    -- The slashing fails at that state.
    (rejected : ∀ after, processAttesterSlashing config checks turn slashing ≠ .ok after)
    (after : BeaconState preset fork) :
    -- The block does not take `state` to `after`.
    processBlock config checks engine state block ≠ .ok after := by
  intro computed
  obtain ⟨run, -⟩ := processBlock_ok computed
  obtain ⟨input, proposed, started, proposedOk, prefixOk⟩ := turned
  -- The steps before the operations are those of the run, so the operations start there too.
  obtain ⟨inputRun, rfl⟩ := started.exists_run
  have sameInput : inputRun.result = run.input.result :=
    OperationsInput.unique (.of_run inputRun) (.of_run run.input)
  obtain ⟨proposed', slashed, -, proposedOk', slashedOk, -⟩ :=
    processOperations_folds_of (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)
      (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) run.operatedOk
  rw [← sameInput] at proposedOk'
  rw [← Array.foldlM_toList] at proposedOk
  obtain rfl := Except.ok.inj (proposedOk.symm.trans proposedOk')
  -- The attester slashings split at the position, so the one there runs at the state it reaches.
  have split := List.take_append_drop j block.body.attesterSlashings.data.toList
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp atJ).1,
    (List.getElem?_eq_some_iff.mp atJ).2] at split
  rw [← split, List.foldlM_append, prefixOk] at slashedOk
  simp only [bind, Except.bind, List.foldlM_cons] at slashedOk
  cases stepped : processAttesterSlashing config checks turn slashing with
  | error fault => rw [stepped] at slashedOk; cases slashedOk
  | ok next => exact rejected next stepped

/-- A relation holds from the state after the operations to the result of a run.

It must hold of each state to itself, and across the sync aggregate.

The sync aggregate runs from Altair to Heze. -/
theorem BlockRun.syncedStep_of {block : BeaconBlock preset fork}
    (step : BeaconState preset fork → BeaconState preset fork → Prop) (refl : ∀ s, step s s)
    (sync : ∀ {s t} (altair : .altair ≤ fork ∧ fork < .pq),
      processSyncAggregate config checks s altair (block.body.syncAggregate altair) = .ok t →
        step s t)
    (run : BlockRun config checks engine state block) : step run.operated run.result := by
  by_cases altair : .altair ≤ fork ∧ fork < .pq
  · exact sync altair (run.syncedOk altair)
  -- Before Altair and from PQ the result is the state after the operations.
  · rw [show run.result = run.operated from run.syncedBefore altair]
    exact refl _

/-- From the state after the operations to the result of a run, a block keeps its frame. -/
theorem BlockRun.frame_syncAggregate {block : BeaconBlock preset fork}
    (run : BlockRun config checks engine state block) : BlockFrame run.operated run.result :=
  run.syncedStep_of BlockFrame BlockFrame.refl fun _ ok => frame_processSyncAggregate ok

/-- A block runs the steps of its operations input, then its operations, then a block frame.

The operations read the parent slot from the latest block header before the block.

The block frame is the sync aggregate from Altair to Heze, and at the other forks nothing. -/
theorem processBlock_operationsInput {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ input last, OperationsInput config checks engine state block input ∧
      processOperations config checks input block.body state.latestBlockHeader.slot = .ok last ∧
      BlockFrame last after ∧
      (if altair : .altair ≤ fork ∧ fork < .pq then
          processSyncAggregate config checks last altair (block.body.syncAggregate altair)
        else pure last) = .ok after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  exact ⟨_, _, .of_run run.input, run.operatedOk, run.frame_syncAggregate, run.syncAggregate_ok⟩

/-- A block runs the steps of its operations input, then three folds, then a block frame. -/
theorem processBlock_folds {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The states between the steps exist.
    ∃ input proposersDone slashingsDone attested,
      -- The steps before the operations take `state` to `input`.
      OperationsInput config checks engine state block input ∧
      -- The proposer slashings take `input` to `proposersDone`.
      block.body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
        input = .ok proposersDone ∧
      -- The attester slashings take `proposersDone` to `slashingsDone`.
      block.body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposersDone = .ok slashingsDone ∧
      -- The attestations, read with the latest block header slot of `state`, reach `attested`.
      block.body.attestations.data.toList.foldlM
        (processAttestation config checks · state.latestBlockHeader.slot ·) slashingsDone =
        .ok attested ∧
      -- The rest of the block, from `attested` to `after`, forms a block frame.
      BlockFrame attested after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  obtain ⟨proposersDone, slashingsDone, attested, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds run.operatedOk
  exact ⟨_, proposersDone, slashingsDone, attested, .of_run run.input, proposersOk, slashingsOk,
    attestedOk, rest.trans run.frame_syncAggregate⟩

/-- A block is a block frame, its operations, then a block frame.

The operations read the parent slot from the latest block header before the block. -/
theorem processBlock_split {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ first last, BlockFrame state first ∧
      processOperations config checks first block.body state.latestBlockHeader.slot = .ok last ∧
      BlockFrame last after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  exact ⟨_, _, frame_operationsInput (.of_run run.input), run.operatedOk, run.frame_syncAggregate⟩

/-- The operations of a block form a frame. -/
theorem frame_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    Frame state after := by
  obtain ⟨_, _, first, attested, last⟩ := processOperations_split computed
  exact first.toFrame.trans <|
    (Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) attested).trans last.toFrame

/-- A block forms a frame. -/
theorem frame_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) : Frame state after := by
  obtain ⟨_, _, first, operated, last⟩ := processBlock_split computed
  exact first.toFrame.trans <| (frame_processOperations operated).trans last.toFrame

/-! ## Relations through the steps of an epoch -/

/-- Joining the activation queue changes neither the exit nor the withdrawable epoch. -/
theorem queueForActivation_epochs {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) :
    queued.exitEpoch = validator.exitEpoch ∧
      queued.withdrawableEpoch = validator.withdrawableEpoch := by
  obtain ⟨_, rfl, -⟩ := queueForActivation_ok computed
  exact ⟨rfl, rfl⟩

/-- Joining the activation queue keeps the effective balance. -/
private theorem queueForActivation_effectiveBalance {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) :
    queued.effectiveBalance = validator.effectiveBalance := by
  obtain ⟨_, rfl, -⟩ := queueForActivation_ok computed
  rfl

/-- Joining the activation queue keeps the public key. -/
private theorem queueForActivation_pubkey {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) :
    queued.pubkey = validator.pubkey := by
  obtain ⟨_, rfl, -⟩ := queueForActivation_ok computed
  rfl

namespace EpochBaseLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochBaseLaws R)

include laws

theorem applyDeltas {rewards penalties : Array Gwei} {index : Nat}
    (computed : Consensus.applyDeltas rewards penalties state index = .ok after) :
    R state after := by
  simp only [Consensus.applyDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, raised, _, _, lowered⟩ := computed
  exact laws.trans (laws.increaseBalance raised) (laws.decreaseBalance lowered)

theorem applyAllDeltas {deltas : RewardsAndPenalties}
    (computed : Consensus.applyAllDeltas state deltas = .ok after) : R state after :=
  laws.foldlM (fun _ _ _ ok => laws.applyDeltas ok) computed

theorem processRewardsAndPenalties
    (computed : Consensus.processRewardsAndPenalties config state = .ok after) :
    R state after := by
  unfold Consensus.processRewardsAndPenalties at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, _, _, applied⟩ := computed
    exact laws.foldlM (fun _ _ _ ok => laws.applyAllDeltas ok) applied
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, applied⟩ := computed
    exact laws.applyAllDeltas applied

theorem updateRegistryEntry {index : Nat}
    (computed : Consensus.updateRegistryEntry config state index = .ok after) : R state after := by
  simp only [Consensus.updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, computed⟩ := computed
  obtain ⟨exitSame, withdrawableSame⟩ := queueForActivation_epochs queuedOk
  have flag : queued.slashed = validator.slashed := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    rfl
  have keysKept : validator.KeysAt fork → queued.KeysAt fork := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    exact id
  have set : R state marked := laws.setValidatorAt_of_sameBalance markedOk found
    (queueForActivation_pubkey queuedOk) flag (fun ordered => by
      rw [exitSame, withdrawableSame]
      exact ordered validator (mem_of_getValidatorAt found))
    (balance := queueForActivation_effectiveBalance queuedOk) (keysKept := keysKept)
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact laws.trans set (laws.initiateValidatorExit exited)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ set

theorem activateValidator {index : ValidatorIndex}
    (computed : Consensus.activateValidator state index = .ok after) : R state after := by
  simp only [Consensus.activateValidator, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, _, _, set⟩ := computed
  exact laws.setValidator_of_sameBalance set found rfl rfl fun ordered =>
    ordered validator (mem_of_getValidator found)

theorem updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (computed : Consensus.updateRegistryEntryElectra config activationEpoch state index =
      .ok after) :
    R state after := by
  obtain ⟨validator, found, steps⟩ := updateRegistryEntryElectra_steps computed
  have kept : ExitsOrdered state → validator.exitEpoch ≤ validator.withdrawableEpoch :=
    fun ordered => ordered validator (mem_of_getValidatorAt found)
  rcases steps with ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, -, set⟩ | ⟨-, -, -, rfl⟩
  · exact laws.setValidatorAt_of_sameBalance set found rfl rfl kept
  · exact laws.initiateValidatorExit exited
  · exact laws.setValidatorAt_of_sameBalance set found rfl rfl kept
  · exact laws.refl _

theorem processRegistryUpdates
    (computed : Consensus.processRegistryUpdates config state = .ok after) : R state after := by
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (R state)
      (fun _ _ _ _ _ before ok => laws.trans before (laws.updateRegistryEntryElectra ok))
      (laws.refl state) computed
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  exact laws.trans (laws.foldlM (fun _ _ _ ok => laws.updateRegistryEntry ok) updatedOk)
    (laws.foldlM (fun _ _ _ ok => laws.activateValidator ok) activated)

theorem applySlashingPenalty {total adjusted : Gwei} {index : Nat}
    (computed : Consensus.applySlashingPenalty state total adjusted index = .ok after) :
    R state after :=
  applySlashingPenalty_rel R laws.refl laws.decreaseBalance computed

theorem applySlashingPenaltyElectra {perIncrement : Gwei} {index : Nat}
    (computed : Consensus.applySlashingPenaltyElectra state perIncrement index = .ok after) :
    R state after :=
  applySlashingPenaltyElectra_rel R laws.refl laws.decreaseBalance computed

theorem processSlashings (computed : Consensus.processSlashings state = .ok after) :
    R state after :=
  processSlashings_rel R laws.refl laws.trans laws.decreaseBalance computed

theorem processEth1DataReset {before : fork < .hegota}
    (computed : Consensus.processEth1DataReset before state = .ok after) : R state after := by
  rw [processEth1DataReset_frame computed]
  exact laws.eth1DataVotes _ _

theorem updateEffectiveBalance {index : Nat}
    (computed : Consensus.updateEffectiveBalance state index = .ok after) : R state after := by
  simp only [Consensus.updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, _, _, _, updated, set⟩ := computed
  refine laws.setValidatorAt set found ⟨rfl, id⟩ rfl
    (fun ordered => ordered validator (mem_of_getValidatorAt found)) fun maxAligned holds => ?_
  exact updatedEffectiveBalance_aligned (maxEffectiveBalanceAtFork_aligned maxAligned validator)
    (holds validator (mem_of_getValidatorAt found)) updated

theorem processEffectiveBalanceUpdates
    (computed : Consensus.processEffectiveBalanceUpdates state = .ok after) : R state after := by
  exact Consensus.processEffectiveBalanceUpdates_induction (R state)
    (fun _ _ _ before ok => laws.trans before (laws.updateEffectiveBalance ok)) (laws.refl state)
    computed

theorem processSlashingsReset (computed : Consensus.processSlashingsReset state = .ok after) :
    R state after := by
  obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq computed
  exact laws.slashings _ _

theorem processInactivityUpdates {altair : .altair ≤ fork}
    (computed : Consensus.processInactivityUpdates config state altair = .ok after) :
    R state after := by
  rw [processInactivityUpdates_frame computed]
  exact laws.inactivityScores _ _

theorem passPendingConsolidations {nextEpoch : Epoch}
    {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
    {result : BeaconState preset fork × Nat}
    (computed : Consensus.passPendingConsolidations nextEpoch state consolidations = .ok result) :
    R state result.1 :=
  (passPendingConsolidations_of R laws.refl laws.trans (fun _ => True)
    (fun _ _ _ lowered raised => laws.trans (laws.decreaseBalance lowered)
      (laws.increaseBalance raised)) (fun _ _ => trivial) computed).2

theorem processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : Consensus.processPendingConsolidations state electra = .ok after) :
    R state after := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  exact laws.trans (laws.passPendingConsolidations passed) (laws.pendingConsolidations _ _)

theorem processHistoricalSummariesUpdate {capella : .shapella ≤ fork}
    (computed : Consensus.processHistoricalSummariesUpdate state capella = .ok after) :
    R state after := by
  obtain ⟨-, -, summaries⟩ := processHistoricalSummariesUpdate_eq computed
  split at summaries
  · obtain ⟨-, -, -, -, -, kept⟩ := summaries
    rw [← kept]
    exact laws.historicalSummaries _ after.historicalSummaries
  · subst summaries
    exact laws.refl _

theorem processHistoricalRootsUpdate {before : fork < .shapella}
    (computed : Consensus.processHistoricalRootsUpdate state before = .ok after) :
    R state after := by
  unfold Consensus.processHistoricalRootsUpdate at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · cases computed
  split at computed
  · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, rfl⟩ := computed
    exact (laws.historicalRoots _ _)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _

theorem processParticipationRecordUpdates {before : fork < .altair}
    (computed : Consensus.processParticipationRecordUpdates state before = .ok after) :
    R state after := by
  cases computed
  exact (laws.participationRecords _)

theorem processSyncCommitteeUpdates {altair : .altair ≤ fork ∧ fork < .pq}
    (computed : Consensus.processSyncCommitteeUpdates state altair = .ok after) :
    R state after := by
  unfold Consensus.processSyncCommitteeUpdates at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' (split at computed <;> try cases computed)
  all_goals first
    | exact laws.refl _
    | exact (laws.syncCommittees _ _ _)

theorem processPtcWindow {gloas : .glamsterdam ≤ fork}
    (computed : Consensus.processPtcWindow config state gloas = .ok after) : R state after := by
  simp only [Consensus.processPtcWindow, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, rfl⟩ := computed
  exact (laws.ptcWindow _ _)

theorem processAggregationCommitteeWindow {pq : .pq ≤ fork}
    (computed : Consensus.processAggregationCommitteeWindow config state pq = .ok after) :
    R state after := by
  simp only [Consensus.processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, rfl⟩ := computed
  exact (laws.aggregationWindow _ _)

end EpochBaseLaws

namespace EpochStepLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochStepLaws R)

include laws

theorem processRandaoMixesReset (computed : Consensus.processRandaoMixesReset state = .ok after) :
    R state after := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq computed
  exact (laws.randaoMixes _ _)

theorem processProposerLookahead {fulu : .fusaka ≤ fork}
    (computed : Consensus.processProposerLookahead state fulu = .ok after) : R state after := by
  simp only [Consensus.processProposerLookahead, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, rfl⟩ := computed
  exact (laws.proposerLookahead _ _)

/-- One stage that is neither justification, the payments, the flag rotation nor the deposits.

Each such stage relates its states under the laws of the steps. -/
theorem epochEdge {stage : EpochStage}
    (ordinary : stage ≠ .justification ∧ stage ≠ .payments ∧ stage ≠ .participation ∧
      stage ≠ .pendingDeposits)
    (computed : EpochStage.action config checks stage state = .ok after) : R state after := by
  have edge := EpochStage.action_cases.mp computed
  cases stage <;> simp only [EpochStage.Edge] at edge
  case justification | payments | participation | pendingDeposits => simp at ordinary
  all_goals first
    | exact laws.processRewardsAndPenalties edge
    | exact laws.processRegistryUpdates edge
    | exact laws.processSlashings edge
    | exact laws.processEffectiveBalanceUpdates edge
    | exact laws.processSlashingsReset edge
    | exact laws.processRandaoMixesReset edge
    | (split at edge
       · first
         | exact laws.processInactivityUpdates edge
         | exact laws.processEth1DataReset edge
         | exact laws.processPendingConsolidations edge
         | exact laws.processHistoricalSummariesUpdate edge
         | exact laws.processSyncCommitteeUpdates edge
         | exact laws.processProposerLookahead edge
         | exact laws.processPtcWindow edge
         | exact laws.processAggregationCommitteeWindow edge
       · first
         | exact laws.processHistoricalRootsUpdate edge
         | exact edge ▸ laws.refl _)

private theorem epochTrace {stages : List EpochStage}
    (ordinary : ∀ k ∈ stages, k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧
      k ≠ .pendingDeposits)
    (trace : EpochTrace (EpochStage.action config checks) stages state after) : R state after :=
  trace.transport R laws.refl laws.trans
    (fun k member _ _ ok => laws.epochEdge (ordinary k member) ok)

/-- From Altair, the epoch transition splits around the builder payments and the flag rotation. -/
theorem processEpochAltair_paymentSplit
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The epoch transition from Altair takes `state` to `after`.
    (computed : Consensus.processEpochAltair config checks state altair = .ok after) :
    -- The states between the parts exist.
    ∃ pending paid rooted,
      -- The steps before the builder payments take `state` to `pending`.
      epochBeforePayments config checks state = .ok pending ∧
      -- The builder payments, which change nothing before Gloas, take `pending` to `paid`.
      (if gloas : .glamsterdam ≤ fork then
        liftAccessor (processBuilderPendingPayments pending gloas) else pure pending) =
          (Except.ok paid : Except TransitionError _) ∧
      -- The next steps, up to the rotation of the flags, are in the relation.
      R paid rooted ∧
      -- After the rotation of the flags, the last steps are in the relation.
      R (processParticipationFlagUpdates rooted altair) after := by
  rw [processEpochAltair_eq_run] at computed
  have trace := EpochTrace.run_ok_iff.mp computed
  obtain ⟨rooted, head, tail⟩ := EpochTrace.append_iff.mp trace
  obtain ⟨pending, initial, middle⟩ := EpochTrace.append_iff.mp head
  cases middle with
  | cons paidOk middle =>
    cases tail with
    | cons rotated tail =>
      have rotation := EpochStage.action_cases.mp rotated
      simp only [EpochStage.Edge, altair, ↓reduceDIte] at rotation
      subst rotation
      refine ⟨pending, _, rooted, ?_, paidOk, laws.epochTrace (by simp) middle,
        laws.epochTrace (by simp) tail⟩
      rw [epochBeforePayments_eq_run]
      exact EpochTrace.run_ok_iff.mpr initial

/-- Before Altair, the epoch transition is justification, then steps in the relation. -/
theorem processEpoch_split_of_lt_altair (before : fork < .altair)
    (computed : Consensus.processEpoch config checks state = .ok after) :
    ∃ justified, processJustificationAndFinalization config state = .ok justified ∧
      R justified after := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  have later (stage : Fork) (ordered : Fork.altair ≤ stage) : ¬ stage ≤ fork :=
    fun h => notAltair (Nat.le_trans ordered h)
  have trace := processEpoch_trace computed
  change EpochTrace _ (.justification :: _) _ _ at trace
  cases trace with
  | cons first rest =>
    refine ⟨_, first, rest.transport R laws.refl laws.trans fun k member _ _ ok => ?_⟩
    -- Before Altair the payments and the deposits change nothing, and the rotation is Phase 0's.
    have edge := EpochStage.action_cases.mp ok
    cases k
    case justification => simp [EpochStage.middleStages, EpochStage.tailStages] at member
    case payments =>
      simp only [EpochStage.Edge, later .glamsterdam (by decide), ↓reduceDIte] at edge
      exact edge ▸ laws.refl _
    case participation =>
      simp only [EpochStage.Edge, notAltair, ↓reduceDIte] at edge
      exact laws.processParticipationRecordUpdates edge
    case pendingDeposits =>
      simp only [EpochStage.Edge, later .pectra (by decide), ↓reduceDIte] at edge
      exact edge ▸ laws.refl _
    all_goals exact laws.epochEdge (by simp) ok

end EpochStepLaws

namespace EpochFrameBaseLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochFrameBaseLaws R)

include laws

theorem passPendingDeposits {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} {deposits : List PendingDeposit} {state : BeaconState preset fork}
    {processed : Gwei} {count : Nat} {postponed : Array PendingDeposit} {pass}
    (computed : Consensus.passPendingDeposits config checks stop nextEpoch available state
      processed count postponed deposits = .ok pass) : R state pass.1.state :=
  passPendingDeposits_of R laws.refl laws.trans (fun ok => laws.applyPendingDeposit ok) computed

theorem processPendingDeposits {electra : .pectra ≤ fork}
    (computed : Consensus.processPendingDeposits config checks state electra = .ok after) :
    R state after :=
  processPendingDeposits_of R laws.refl laws.trans (fun ok => laws.applyPendingDeposit ok)
    laws.pendingDeposits computed

end EpochFrameBaseLaws

namespace EpochFrameLaws

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}
  (laws : EpochFrameLaws R)

include laws

theorem processPendingBalances
    (computed : Consensus.processPendingBalances config checks state = .ok after) :
    R state after := by
  unfold Consensus.processPendingBalances at computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, deposited, consolidated⟩ := computed
    exact laws.trans (laws.processPendingDeposits deposited)
      (laws.processPendingConsolidations consolidated)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ laws.refl _

/-- The steps of an epoch before the payments are justification, then steps in the relation. -/
theorem epochBeforePayments_split
    (computed : epochBeforePayments config checks state = .ok after) :
    ∃ justified, processJustificationAndFinalization config state = .ok justified ∧
      R justified after := by
  rw [epochBeforePayments_eq_run] at computed
  have trace := EpochTrace.run_ok_iff.mp computed
  cases trace with
  | cons first rest =>
    refine ⟨_, first, rest.transport R laws.refl laws.trans ?_⟩
    intro k member a b ok
    by_cases deposits : k = .pendingDeposits
    · subst k
      have edge := EpochStage.action_cases.mp ok
      simp only [EpochStage.Edge] at edge
      split at edge
      · exact laws.processPendingDeposits edge
      · exact edge ▸ laws.refl _
    refine laws.toEpochStepLaws.epochEdge ⟨?_, ?_, ?_, deposits⟩ ok <;> rintro rfl <;>
      simp at member

/-- From Altair, the epoch is justification, then steps in the relation, then the flag rotation.

Then steps in the relation follow it, assuming the builder payments are in the relation. -/
theorem processEpochAltair_rotationSplit
    (payments : ∀ {state after : BeaconState preset fork} (gloas : .glamsterdam ≤ fork),
      processBuilderPendingPayments state gloas = .ok after → R state after)
    {altair : .altair ≤ fork}
    (computed : Consensus.processEpochAltair config checks state altair = .ok after) :
    ∃ justified rooted, processJustificationAndFinalization config state = .ok justified ∧
      R justified rooted ∧ R (processParticipationFlagUpdates rooted altair) after := by
  obtain ⟨pending, paid, rooted, initial, payment, middle, tail⟩ :=
    laws.processEpochAltair_paymentSplit computed
  obtain ⟨justified, first, head⟩ := laws.epochBeforePayments_split initial
  have paidStep : R pending paid := by
    split at payment
    · exact payments _ (liftAccessor_ok.mp payment)
    · simp only [pure, Except.pure, Except.ok.injEq] at payment
      exact payment ▸ laws.refl _
  exact ⟨justified, rooted, first, laws.trans head (laws.trans paidStep middle), tail⟩

end EpochFrameLaws

/-! ## The steps of an epoch -/

theorem frame_applyDeltas {rewards penalties : Array Gwei} {index : Nat}
    (computed : applyDeltas rewards penalties state index = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.applyDeltas computed

theorem frame_applyAllDeltas {deltas : RewardsAndPenalties}
    (computed : applyAllDeltas state deltas = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.applyAllDeltas computed

theorem frame_processRewardsAndPenalties
    (computed : processRewardsAndPenalties config state = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processRewardsAndPenalties computed

theorem frame_updateRegistryEntry {index : Nat}
    (computed : updateRegistryEntry config state index = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.updateRegistryEntry computed

theorem frame_activateValidator {index : ValidatorIndex}
    (computed : activateValidator state index = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.activateValidator computed

theorem frame_updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.updateRegistryEntryElectra computed

theorem frame_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.processRegistryUpdates computed

theorem frame_applySlashingPenalty {total adjusted : Gwei} {index : Nat}
    (computed : applySlashingPenalty state total adjusted index = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.applySlashingPenalty computed

theorem frame_applySlashingPenaltyElectra {perIncrement : Gwei} {index : Nat}
    (computed : applySlashingPenaltyElectra state perIncrement index = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.applySlashingPenaltyElectra computed

theorem frame_processSlashings (computed : processSlashings state = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processSlashings computed

theorem frame_processEth1DataReset {before : fork < .hegota}
    (computed : processEth1DataReset before state = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.processEth1DataReset computed

theorem frame_updateEffectiveBalance {index : Nat}
    (computed : updateEffectiveBalance state index = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.updateEffectiveBalance computed

theorem frame_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.processEffectiveBalanceUpdates computed

theorem frame_processSlashingsReset (computed : processSlashingsReset state = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processSlashingsReset computed

theorem frame_processRandaoMixesReset (computed : processRandaoMixesReset state = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processRandaoMixesReset computed

theorem frame_processHistoricalRootsUpdate {before : fork < .shapella}
    (computed : processHistoricalRootsUpdate state before = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processHistoricalRootsUpdate computed

theorem frame_processParticipationRecordUpdates {before : fork < .altair}
    (computed : processParticipationRecordUpdates state before = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processParticipationRecordUpdates computed

theorem frame_processInactivityUpdates {altair : .altair ≤ fork}
    (computed : processInactivityUpdates config state altair = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processInactivityUpdates computed

theorem frame_passPendingDeposits {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      MutatorFrame state pass.1.state := by
  intro deposits state processed count postponed pass computed
  exact mutatorEpochFrameLaws.passPendingDeposits computed

theorem frame_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processPendingDeposits computed

theorem frame_passPendingConsolidations {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      MutatorFrame state result.1 := by
  intro consolidations state result computed
  exact mutatorEpochFrameLaws.passPendingConsolidations computed

theorem frame_processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processPendingConsolidations computed

theorem frame_processPendingBalances
    (computed : processPendingBalances config checks state = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processPendingBalances computed

theorem frame_processHistoricalSummariesUpdate {capella : .shapella ≤ fork}
    (computed : processHistoricalSummariesUpdate state capella = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processHistoricalSummariesUpdate computed

theorem frame_processSyncCommitteeUpdates {altair : .altair ≤ fork ∧ fork < .pq}
    (computed : processSyncCommitteeUpdates state altair = .ok after) :
    MutatorFrame state after :=
  mutatorEpochFrameLaws.processSyncCommitteeUpdates computed

theorem frame_processProposerLookahead {fulu : .fusaka ≤ fork}
    (computed : processProposerLookahead state fulu = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.processProposerLookahead computed

theorem frame_processPtcWindow {gloas : .glamsterdam ≤ fork}
    (computed : processPtcWindow config state gloas = .ok after) : MutatorFrame state after :=
  mutatorEpochFrameLaws.processPtcWindow computed

theorem frame_processBuilderPendingPayments {gloas : .glamsterdam ≤ fork}
    (computed : processBuilderPendingPayments state gloas = .ok after) :
    MutatorFrame state after := by
  rw [processBuilderPendingPayments_eq computed]
  exact ⟨EpochFrame.of_validators ⟨rfl, rfl⟩, .of_eq rfl rfl⟩

theorem frame_processParticipationFlagUpdates (state : BeaconState preset fork)
    (altair : .altair ≤ fork) : EpochFrame state (processParticipationFlagUpdates state altair) :=
  EpochFrame.of_validators ⟨rfl, rfl⟩

/-- From Altair, the epoch transition is justification, then a mutator frame.

The rotation of the participation flags follows, then another mutator frame. -/
theorem processEpochAltair_split {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) :
    ∃ justified rooted, processJustificationAndFinalization config state = .ok justified ∧
      MutatorFrame justified rooted ∧
      MutatorFrame (processParticipationFlagUpdates rooted altair) after := by
  exact mutatorEpochFrameLaws.processEpochAltair_rotationSplit
    (fun _ ok => frame_processBuilderPendingPayments ok) computed

/-- From Altair, the epoch transition is justification, then steps that form an epoch frame. -/
theorem processEpochAltair_frame {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) :
    ∃ justified, processJustificationAndFinalization config state = .ok justified ∧
      EpochFrame justified after := by
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ := processEpochAltair_split computed
  exact ⟨justified, justifiedOk, head.toEpochFrame.trans <|
    (frame_processParticipationFlagUpdates rooted altair).trans tail.toEpochFrame⟩

/-- The epoch transition is justification, then steps that form an epoch frame.

This holds at every fork. -/
theorem processEpoch_frame (computed : processEpoch config checks state = .ok after) :
    ∃ justified, processJustificationAndFinalization config state = .ok justified ∧
      EpochFrame justified after := by
  by_cases altair : .altair ≤ fork
  · rw [processEpoch_of_altair altair] at computed
    exact processEpochAltair_frame computed
  obtain ⟨justified, justifiedOk, frame⟩ :=
    mutatorEpochFrameLaws.processEpoch_split_of_lt_altair (Nat.lt_of_not_le altair) computed
  exact ⟨justified, justifiedOk, frame.toEpochFrame⟩

/-! ## Justification and the epoch transition -/

/-- Justification and finalization keep the registry, the roots, the header and other fields. -/
theorem processJustificationAndFinalization_keeps
    -- Justification and finalization take `state` to `after`.
    (computed : processJustificationAndFinalization config state = .ok after) :
    -- The genesis time stays.
    after.genesisTime = state.genesisTime ∧
      -- The buffer of block roots stays.
      after.blockRoots = state.blockRoots ∧
      -- The latest block header stays.
      after.latestBlockHeader = state.latestBlockHeader ∧
      -- From Gloas, the latest block hash stays.
      after.latestBlockHash = state.latestBlockHash ∧
      -- From Gloas, the latest bid stays.
      after.latestExecutionPayloadBid = state.latestExecutionPayloadBid ∧
      -- The registry stays.
      after.validators = state.validators ∧
      -- The fork versions stay.
      after.forkVersions = state.forkVersions ∧
      -- The genesis validators root stays.
      after.genesisValidatorsRoot = state.genesisValidatorsRoot ∧
      -- The flags of the previous epoch stay.
      after.previousEpochParticipation = state.previousEpochParticipation ∧
      -- The flags of the current epoch stay.
      after.currentEpochParticipation = state.currentEpochParticipation := by
  obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok computed
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have rest := weighJustificationAndFinalization_frame weighed
    exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest],
      by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩

/-- The current justified epoch is at most the previous epoch. -/
def JustifiedSettled (state : BeaconState preset fork) : Prop :=
  state.currentJustifiedCheckpoint.epoch ≤ getPreviousEpoch state

/-- The properties that each valid block keeps.

The fifth one says that each effective balance is a whole number of increments.

It holds when the largest effective balances of the preset are whole numbers of increments. -/
structure Invariant (state : BeaconState preset fork) : Prop where
  -- The registry and the balances keep one entry for each validator.
  balancesMatch : BalancesMatch state
  -- Each validator may withdraw no earlier than it exits.
  exitsOrdered : ExitsOrdered state
  -- The finalized, previous justified and current justified epochs stay in increasing order.
  ordered : CheckpointsOrdered state
  -- The current justified epoch is at most the previous epoch.
  --
  -- So the next epoch transition cannot lower the finalized epoch.
  settled : JustifiedSettled state
  aligned : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned state
  -- From Capella, the next sweep of withdrawals starts inside the registry, or at zero.
  sweepStartInside : SweepStartInside state
  -- From Gloas, the next sweep of builders starts inside the registry of builders, or at zero.
  builderSweepStartInside : BuilderSweepStartInside state
  -- From Electra, each queued partial withdrawal names a validator of the registry.
  partialWithdrawalsInside : PartialWithdrawalsInside state
  -- Each position of the registry fits a 64-bit validator index.
  registryIndexable : state.RegistryIndexable
  -- Each validator holds zero in the keys that the layout of the fork omits.
  keysOfFork : KeysOfFork state
  -- From Gloas, each builder holds what the layout of the fork gives back.
  builderKeysOfFork : BuilderKeysOfFork state

theorem Frame.invariant (frame : Frame state after) (holds : Invariant state) :
    Invariant after where
  balancesMatch := frame.balancesMatch holds.balancesMatch
  exitsOrdered := frame.exitsOrdered holds.exitsOrdered
  ordered := by
    have := holds.ordered
    unfold CheckpointsOrdered at this ⊢
    rw [frame.finalized, frame.previousJustified, frame.currentJustified]
    exact this
  settled := by
    have := holds.settled
    unfold JustifiedSettled getPreviousEpoch getCurrentEpoch at this ⊢
    rw [frame.currentJustified, frame.slot]
    exact this
  aligned maxAligned := frame.aligned maxAligned (holds.aligned maxAligned)
  sweepStartInside := frame.sweepStartInside holds.sweepStartInside
  builderSweepStartInside := frame.builderSweepStartInside holds.builderSweepStartInside
  partialWithdrawalsInside := frame.partialWithdrawalsInside holds.partialWithdrawalsInside
  registryIndexable := frame.registryIndexable holds.registryIndexable
  keysOfFork := frame.keysOfFork holds.keysOfFork
  builderKeysOfFork := frame.builderKeysOfFork holds.builderKeysOfFork

/-- Justification and finalization keep checkpoints in order and never lower the finalized epoch. -/
theorem processJustificationAndFinalization_invariant
    -- The finalized, previous justified and current justified epochs are in order.
    (ordered : CheckpointsOrdered state)
    -- The current justified epoch is at most the previous epoch.
    (settled : JustifiedSettled state)
    -- Justification and finalization take `state` to `after`.
    (computed : processJustificationAndFinalization config state = .ok after) :
    -- The checkpoints of `after` are in order.
    CheckpointsOrdered after ∧
      -- The finalized epoch does not fall.
      state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch ∧
      -- The new current justified epoch is at most the current epoch.
      after.currentJustifiedCheckpoint.epoch ≤ getCurrentEpoch state ∧
      -- The registry stays.
      after.slot = state.slot ∧ after.validators = state.validators ∧
      -- The balances stay.
      after.balances = state.balances := by
  obtain ⟨ordered', finalized⟩ :=
    processJustificationAndFinalization_ordered ordered settled computed
  have previous := getPreviousEpoch_le state
  obtain same | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok computed
  · subst same
    exact ⟨ordered', finalized, UInt64.le_trans settled previous, rfl, rfl, rfl⟩
  · obtain ⟨_, current, _, -⟩ := weighJustificationAndFinalization_checkpoints weighed
    have rest := weighJustificationAndFinalization_frame weighed
    refine ⟨ordered', finalized, ?_, by rw [← rest], by rw [← rest], by rw [← rest]⟩
    rcases current with same | same | same
    · rw [same]
      exact UInt64.le_trans settled previous
    · rw [same]
      exact previous
    · rw [same]
      exact UInt64.le_refl _

/-- What an epoch transition keeps when it is justification, then steps that keep the frame. -/
private theorem epoch_invariant {justified : BeaconState preset fork} (holds : Invariant state)
    (justifiedOk : processJustificationAndFinalization config state = .ok justified)
    (frame : Frame justified after) :
    after.slot = state.slot ∧ BalancesMatch after ∧ ExitsOrdered after ∧
      CheckpointsOrdered after ∧
      state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch ∧
      after.currentJustifiedCheckpoint.epoch ≤ getCurrentEpoch state := by
  obtain ⟨ordered, finalized, current, slot, validators, balances⟩ :=
    processJustificationAndFinalization_invariant holds.ordered holds.settled justifiedOk
  have balancesMatch : BalancesMatch justified := by
    have := holds.balancesMatch
    unfold BalancesMatch at this ⊢
    rw [validators, balances]
    exact this
  have exitsOrdered : ExitsOrdered justified := by
    have := holds.exitsOrdered
    unfold ExitsOrdered at this ⊢
    rw [validators]
    exact this
  refine ⟨frame.slot.trans slot, frame.balancesMatch balancesMatch,
    frame.exitsOrdered exitsOrdered, ?_, ?_, ?_⟩
  · unfold CheckpointsOrdered at ordered ⊢
    rw [frame.finalized, frame.previousJustified, frame.currentJustified]
    exact ordered
  · rw [frame.finalized]
    exact finalized
  · rw [frame.currentJustified]
    exact current

/-- An epoch transition keeps the effective balances whole when the largest ones are. -/
private theorem processEpoch_aligned (holds : Invariant state)
    (computed : processEpoch config checks state = .ok after)
    (maxAligned : MaxEffectiveBalancesAligned preset) : EffectiveBalancesAligned after := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  obtain ⟨_, _, _, _, validators, _⟩ :=
    processJustificationAndFinalization_invariant holds.ordered holds.settled justifiedOk
  refine frame.toFrame.aligned maxAligned ?_
  unfold EffectiveBalancesAligned
  rw [validators]
  exact holds.aligned maxAligned

/-- An epoch transition keeps the start of the sweep of withdrawals inside the registry. -/
theorem processEpoch_sweepStartInside (holds : SweepStartInside state)
    (computed : processEpoch config checks state = .ok after) : SweepStartInside after := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  refine frame.sweepStartInside ?_
  -- Justification changes only the checkpoints and their bits.
  rw [processJustificationAndFinalization_eq justifiedOk]
  exact holds

/-- An epoch transition keeps the start of the sweep of builders inside their registry. -/
theorem processEpoch_builderSweepStartInside (holds : BuilderSweepStartInside state)
    (computed : processEpoch config checks state = .ok after) :
    BuilderSweepStartInside after := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  refine frame.builderSweepStartInside ?_
  -- Justification changes only the checkpoints and their bits.
  rw [processJustificationAndFinalization_eq justifiedOk]
  exact holds

/-- An epoch transition keeps each queued partial withdrawal naming a validator. -/
theorem processEpoch_partialWithdrawalsInside (holds : PartialWithdrawalsInside state)
    (computed : processEpoch config checks state = .ok after) :
    PartialWithdrawalsInside after := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  refine frame.partialWithdrawalsInside ?_
  -- Justification changes only the checkpoints and their bits.
  rw [processJustificationAndFinalization_eq justifiedOk]
  exact holds

/-- After an epoch transition, each position of the registry still fits a 64-bit index. -/
theorem processEpoch_registryIndexable (holds : state.RegistryIndexable)
    (computed : processEpoch config checks state = .ok after) : after.RegistryIndexable := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  refine frame.registryIndexable ?_
  -- Justification changes only the checkpoints and their bits.
  rw [processJustificationAndFinalization_eq justifiedOk]
  exact holds

/-- The epoch transition keeps what each validator holds in the fields its layout omits. -/
theorem processEpoch_keysOfFork (holds : KeysOfFork state)
    (computed : processEpoch config checks state = .ok after) : KeysOfFork after := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  refine frame.keysOfFork ?_
  -- Justification changes only the checkpoints and their bits.
  rw [processJustificationAndFinalization_eq justifiedOk]
  exact holds

/-- The epoch transition keeps every builder fitting the layout of the fork. -/
theorem processEpoch_builderKeysOfFork (holds : BuilderKeysOfFork state)
    (computed : processEpoch config checks state = .ok after) : BuilderKeysOfFork after := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  refine frame.builderKeysOfFork ?_
  -- Justification changes only the checkpoints and their bits.
  rw [processJustificationAndFinalization_eq justifiedOk]
  exact holds

/-- The epoch transition keeps the order of the checkpoints and the slot.

The finalized epoch does not decrease.

The current justified epoch ends at most at the current epoch.

The registry keeps one balance for each validator, and each exit no later than its withdrawal. -/
theorem processEpoch_invariant (holds : Invariant state)
    (computed : processEpoch config checks state = .ok after) :
    after.slot = state.slot ∧ BalancesMatch after ∧ ExitsOrdered after ∧
      CheckpointsOrdered after ∧
      state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch ∧
      after.currentJustifiedCheckpoint.epoch ≤ getCurrentEpoch state := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  exact epoch_invariant holds justifiedOk frame.toFrame

/-! ## Slots and blocks -/

theorem frame_processSlot (computed : processSlot state = .ok after) : Frame state after := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact Frame.of_validators ⟨rfl, rfl⟩

/-- One slot keeps the invariant, and the finalized epoch does not decrease.

When the slot ends an epoch, the current justified epoch is at most that epoch.

The next slot starts the next epoch, whose previous epoch is that one. -/
theorem advanceSlot_invariant (holds : Invariant state)
    (computed : advanceSlot config checks state = .ok after) :
    Invariant after ∧ state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := frame_processSlot run.cachedOk
  have cachedHolds := cachedFrame.invariant holds
  have stateEpoch := getCurrentEpoch_toNat state
  obtain ⟨boundary, epochedOk⟩ | ⟨notBoundary, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨_, balancesMatch, exitsOrdered, ordered, finalized, current⟩ :=
      processEpoch_invariant cachedHolds epochedOk
    have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    have whole := fun maxAligned => processEpoch_aligned cachedHolds epochedOk maxAligned
    have inside := processEpoch_sweepStartInside cachedHolds.sweepStartInside epochedOk
    have builderInside :=
      processEpoch_builderSweepStartInside cachedHolds.builderSweepStartInside epochedOk
    have partialsInside :=
      processEpoch_partialWithdrawalsInside cachedHolds.partialWithdrawalsInside epochedOk
    have indexable := processEpoch_registryIndexable cachedHolds.registryIndexable epochedOk
    have keys := processEpoch_keysOfFork cachedHolds.keysOfFork epochedOk
    have builderKeys := processEpoch_builderKeysOfFork cachedHolds.builderKeysOfFork epochedOk
    refine ⟨⟨balancesMatch, exitsOrdered, ordered, ?_, whole, inside, builderInside,
      partialsInside, indexable, keys, builderKeys⟩, ?_⟩
    · have current' := UInt64.le_iff_toNat_le.mp current
      rw [getCurrentEpoch_toNat, cachedFrame.slot] at current'
      unfold JustifiedSettled
      rw [UInt64.le_iff_toNat_le, getPreviousEpoch_toNat, getCurrentEpoch_toNat]
      dsimp only
      omega
    · rw [← cachedFrame.finalized]
      exact finalized
  · rw [AdvanceSlotRun.result, same]
    have step := nextSlot_epoch_of_inside run.next_toNat notBoundary
    refine ⟨⟨cachedHolds.balancesMatch, cachedHolds.exitsOrdered, cachedHolds.ordered, ?_,
      cachedHolds.aligned, cachedHolds.sweepStartInside, cachedHolds.builderSweepStartInside,
      cachedHolds.partialWithdrawalsInside, cachedHolds.registryIndexable,
      cachedHolds.keysOfFork, cachedHolds.builderKeysOfFork⟩, ?_⟩
    · have settled := UInt64.le_iff_toNat_le.mp holds.settled
      rw [getPreviousEpoch_toNat, getCurrentEpoch_toNat] at settled
      unfold JustifiedSettled
      rw [UInt64.le_iff_toNat_le, getPreviousEpoch_toNat, getCurrentEpoch_toNat]
      dsimp only
      rw [cachedFrame.currentJustified, step]
      exact settled
    · rw [cachedFrame.finalized]
      exact UInt64.le_refl _

/-- Successful slots compose a relation while retaining the invariant and finalized order. -/
theorem advanceSlots_invariant_of
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation holds from each state to itself.
    (refl : ∀ state, R state state)
    -- The relation is transitive when the finalized epoch does not fall from middle to last.
    (trans : ∀ {first middle last},
      middle.finalizedCheckpoint.epoch ≤ last.finalizedCheckpoint.epoch →
      R first middle → R middle last → R first last)
    -- Each slot from a state with the invariant relates its states.
    (step : ∀ {state after}, Invariant state →
      advanceSlot config checks state = .ok after → R state after) :
    -- For any count of slots, from a state with the invariant.
    ∀ {count : Nat} {state after : BeaconState preset fork}, Invariant state →
      -- The slots take `state` to `after`.
      advanceSlots config checks count state = .ok after →
      -- The state `after` has the invariant.
      Invariant after ∧
        -- The finalized epoch does not fall.
        state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch ∧
        -- The relation holds from `state` to `after`.
        R state after := fun holds computed =>
  relation_of_advanceSlots (fun s t => Invariant s → Invariant t ∧
      s.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch ∧ R s t)
    (fun s holds => ⟨holds, UInt64.le_refl _, refl s⟩)
    (fun one two holds =>
      let ⟨middleHolds, first, related⟩ := one holds
      let ⟨lastHolds, second, rest⟩ := two middleHolds
      ⟨lastHolds, UInt64.le_trans first second, trans second related rest⟩)
    (fun ok holds =>
      let ⟨afterHolds, ordered⟩ := advanceSlot_invariant holds ok
      ⟨afterHolds, ordered, step holds ok⟩)
    computed holds

theorem advanceSlots_invariant
    {count : Nat} {state after : BeaconState preset fork} (holds : Invariant state)
    (computed : advanceSlots config checks count state = .ok after) :
    Invariant after ∧ state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch := by
  obtain ⟨afterHolds, ordered, _⟩ := advanceSlots_invariant_of (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) holds computed
  exact ⟨afterHolds, ordered⟩

/-- Advancing to a later slot keeps the invariant.

The finalized epoch does not decrease. -/
theorem processSlots_invariant {slot : Slot} (holds : Invariant state)
    (computed : processSlots config checks state slot = .ok after) :
    Invariant after ∧ state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch :=
  advanceSlots_invariant holds (processSlots_ok_iff.mp computed).2

/-- Each valid block keeps the invariant, and the finalized epoch never decreases.

This holds for every signature check and with or without validating the result. -/
theorem stateTransition_invariant
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool} (holds : Invariant state)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    Invariant after ∧ state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  obtain ⟨advancedHolds, finalized⟩ := processSlots_invariant holds run.advancedOk
  have frame := frame_processBlock run.block.processedOk
  refine ⟨frame.invariant advancedHolds, ?_⟩
  rw [frame.finalized]
  exact finalized

/-- One slot keeps one balance for each validator, from that fact alone. -/
theorem advanceSlot_balancesMatch
    -- The state before the slot has one balance for each validator.
    (matched : BalancesMatch state)
    -- Advancing one slot takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after) :
    -- The state after the slot also has one balance for each validator.
    BalancesMatch after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : BalancesMatch run.cached :=
    (frame_processSlot run.cachedOk).balancesMatch matched
  have epoched : BalancesMatch run.epoched := by
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨-, same⟩
    · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochOk
      have justifiedMatched : BalancesMatch justified := by
        rw [processJustificationAndFinalization_eq justifiedOk]
        exact cached
      exact frame.toFrame.balancesMatch justifiedMatched
    · rw [same]
      exact cached
  exact epoched

/-- Advancing to a later slot keeps one balance for each validator, from that fact alone. -/
theorem processSlots_balancesMatch {slot : Slot}
    -- The state before advancing has one balance for each validator.
    (matched : BalancesMatch state)
    -- Advancing to `slot` takes `state` to `after`.
    (computed : processSlots config checks state slot = .ok after) :
    -- The state after advancing also has one balance for each validator.
    BalancesMatch after :=
  relation_of_advanceSlots (config := config) (checks := checks)
    (fun s t => BalancesMatch s → BalancesMatch t) (fun _ => id) (fun one two => two ∘ one)
    (fun ok holds => advanceSlot_balancesMatch holds ok) (processSlots_ok_iff.mp computed).2
    matched

/-- A state transition keeps one balance for each validator, from that fact alone. -/
theorem stateTransition_balancesMatch
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The state before the transition has one balance for each validator.
    (matched : BalancesMatch state)
    -- The transition takes `state` to `after`.
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    -- The state after the transition also has one balance for each validator.
    BalancesMatch after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (frame_processBlock run.block.processedOk).balancesMatch
    (processSlots_balancesMatch matched run.advancedOk)

/-- An epoch stage other than justification is a frame step. -/
theorem EpochStage.Edge.frame {f : Fork} {a b : BeaconState preset f} {k : EpochStage}
    (edge : EpochStage.Edge config checks k a b) (other : k ≠ .justification) :
    Frame a b := by
  by_cases ordinary : k ≠ .payments ∧ k ≠ .participation ∧ k ≠ .pendingDeposits
  · exact mutatorEpochFrameLaws.toEpochStepLaws.epochEdge
      ⟨other, ordinary⟩ (EpochStage.action_cases.mpr edge) |>.toFrame
  cases k
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact (frame_processBuilderPendingPayments edge).toFrame
    · cases edge; exact Frame.refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · cases edge; exact (frame_processParticipationFlagUpdates _ _).toFrame
    · exact (frame_processParticipationRecordUpdates edge).toFrame
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact (frame_processPendingDeposits edge).toFrame
    · cases edge; exact Frame.refl _
  all_goals exact (ordinary ⟨nofun, nofun, nofun⟩).elim

/-- An epoch stage other than justification preserves matching registry and balance sizes. -/
theorem EpochStage.Edge.balancesMatch_of_not_justification
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {f : Fork} {a b : BeaconState preset f} {k : EpochStage}
    (edge : EpochStage.Edge config checks k a b) (other : k ≠ .justification)
    (matched : BalancesMatch a) : BalancesMatch b :=
  (edge.frame other).balancesMatch matched

end EthLib.Consensus
