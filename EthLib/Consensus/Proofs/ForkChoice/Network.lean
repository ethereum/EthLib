module

public import EthLib.Consensus.Proofs.Containers.State
public import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
public import EthLib.Consensus.Proofs.ForkChoice.ForwardClock
public import EthLib.Consensus.Proofs.Models.Network.Model
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins

/-!
# Proofs: honest validators that run the fork choice over the network

Each honest validator keeps a store of the fork choice.

At each move it ticks its store to the current time, or processes a message of its view.

The messages are those of the fork choice handlers.

The store of each honest validator stays reachable from the anchor along every execution.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- A message of the fork choice. -/
inductive Message (preset : Preset) (fork : Fork)
  /-- A signed block. -/
  | block (signed : SignedBeaconBlock preset fork)
  /-- An attestation. -/
  | attestation (attestation : Attestation preset fork)
  /-- An attester slashing. -/
  | attesterSlashing (slashing : AttesterSlashing preset fork)
  /-- From Gloas, a vote of a member of the payload committee. -/
  | payloadAttestation (gloas : .glamsterdam ≤ fork) (message : PayloadAttestationMessage)
  /-- From Gloas, a signed envelope. -/
  | envelope (gloas : .glamsterdam ≤ fork) (signed : SignedExecutionPayloadEnvelope preset fork)

/-- From Fulu, a standalone attester slashing needs a store epoch before the pause.

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Activation and End, gives the epoch rule.

Its §Attester Slashings Outside Blocks forbids the handler during the pause. -/
def StandaloneSlashingsOpen (config : Config) (store : Store preset fork) : Prop :=
  -- Before Fulu it reads no clock; unlike the topic, it adds no gossip allowance.
  .fusaka ≤ fork → ∃ epoch, store.getCurrentStoreEpoch config = .ok epoch ∧
    epoch < config.ATTESTER_SLASHINGS_DISABLED_EPOCH

/-- From Fulu, a store that reads the disabled epoch or a later one is in the pause. -/
theorem not_standaloneSlashingsOpen_of_le {config : Config} {store : Store preset fork}
    {epoch : Epoch}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The store reads this epoch.
    (read : store.getCurrentStoreEpoch config = .ok epoch)
    -- The epoch is the disabled one or later.
    (paused : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ epoch) :
    -- Then the store cannot process standalone slashings.
    ¬ StandaloneSlashingsOpen config store := by
  intro allowed
  obtain ⟨_, found, early⟩ := allowed fulu
  rw [read] at found
  cases found
  exact UInt64.not_lt.mpr paused early

/-- The moves of the store of an honest validator, at a time and with a view.

Every other move than a tick processes a message of the view, or one operation of a block in it.

A message that the handler rejects leaves the store as it was, and may be processed later.

Carried operations can be retried and interleaved with other moves, without an ordered queue. -/
inductive Handles (config : Config) (checks : SignatureChecks) (sources : BlockSources preset fork)
    (time : ℕ) (view : Set (Message preset fork)) (store : Store preset fork) :
    Store preset fork → Prop
  /-- The store after a tick at the time. -/
  | tick {after : Store preset fork} :
    -- A tick sets the store to the time, which must fit in 64 bits.
    --
    -- That time must not lie before the clock of the store.
    store.timeMs.toNat ≤ time → time < 2 ^ 64 → store.onTick config time.toUInt64 = .ok after →
      Handles config checks sources time view store after
  /-- The store after admitting a block of the view. -/
  | block {after : Store preset fork} {signed : SignedBeaconBlock preset fork} :
    -- Blocks are judged with the given sources outside the beacon chain.
    .block signed ∈ view → store.onBlock config checks sources signed = .ok after →
      Handles config checks sources time view store after
  /-- The store after an attestation carried by a block of the view that the store holds. -/
  | blockAttestation {after : Store preset fork}
      {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
      {attestation : Attestation preset fork} :
    -- A received block and its carried votes and slashings are processed separately.
    .block signed ∈ view →
      -- An operation of a block is processed only when the store holds that block.
      SszType.hashTreeRoot signed.message = .ok blockRoot → store.blocks.contains blockRoot →
      attestation ∈ signed.message.body.attestations.data →
      -- A rejected carried operation leaves the block and earlier updates in the store.
      store.onAttestation config checks attestation true = .ok after →
      Handles config checks sources time view store after
  /-- The store after a slashing carried by a block of the view that the store holds. -/
  | blockAttesterSlashing {after : Store preset fork}
      {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
      {slashing : AttesterSlashing preset fork} :
    .block signed ∈ view →
      SszType.hashTreeRoot signed.message = .ok blockRoot → store.blocks.contains blockRoot →
      slashing ∈ signed.message.body.attesterSlashings.data →
      store.onAttesterSlashing config checks slashing = .ok after →
      Handles config checks sources time view store after
  /-- The store after an attestation of the view. -/
  | attestation {after : Store preset fork} {attestation : Attestation preset fork} :
    .attestation attestation ∈ view →
      store.onAttestation config checks attestation false = .ok after →
      Handles config checks sources time view store after
  /-- The store after a standalone attester slashing outside the pause. -/
  | attesterSlashing {after : Store preset fork} {slashing : AttesterSlashing preset fork} :
    (.attesterSlashing slashing ∈ view ∧ StandaloneSlashingsOpen config store) →
      store.onAttesterSlashing config checks slashing = .ok after →
      Handles config checks sources time view store after
  /-- From Gloas, the store after a vote of the payload committee from the view. -/
  | payloadAttestation {after : Store preset fork} {gloas : .glamsterdam ≤ fork}
      {message : PayloadAttestationMessage} :
    .payloadAttestation gloas message ∈ view →
      store.onPayloadAttestationMessage config checks gloas message false = .ok after →
      Handles config checks sources time view store after
  /-- From Gloas, the store after a signed envelope of the view. -/
  | envelope {after : Store preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    .envelope gloas signed ∈ view →
      -- Envelopes are judged with the given sources outside the beacon chain.
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      Handles config checks sources time view store after

/-- The protocol where honest validators run the fork choice.

The signed statements of a message and the messages that honest validators send are parameters.

The moves of an honest validator are those of its store, with sources shared by all.

Those sources cover what lies outside the beacon chain, such as the execution engine. -/
def forkChoice {ν κ : Type*} (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (signed : Message preset fork → Set (ν × κ))
    (sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop) :
    Protocol ν (Message preset fork) (Store preset fork) κ where
  signed := signed
  Sends := sends
  Moves := fun _ time view store after => Handles config checks sources time view store after

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- During the pause, a standalone attester slashing adds no move to any view. -/
theorem handles_insert_attesterSlashing_iff {checks : SignatureChecks}
    {sources : BlockSources preset fork} {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset fork} {slashing : AttesterSlashing preset fork}
    -- The store cannot process standalone slashings.
    (closed : ¬ StandaloneSlashingsOpen config store) :
    -- A move with the slashing added to the view is a move with the view alone.
    Handles config checks sources time (insert (.attesterSlashing slashing) view) store after ↔
      Handles config checks sources time view store after := by
  -- Both directions keep every other message, including a block that carries the slashing.
  have transfer {v w : Set (Message preset fork)}
      (keep : ∀ m ∈ v, m ≠ .attesterSlashing slashing → m ∈ w)
      (move : Handles config checks sources time v store after) :
      Handles config checks sources time w store after := by
    cases move with
    | tick le fits ok => exact .tick le fits ok
    | block mem ok => exact .block (keep _ mem (by simp)) ok
    | blockAttestation mem root held carried ok =>
      exact .blockAttestation (keep _ mem (by simp)) root held carried ok
    | blockAttesterSlashing mem root held carried ok =>
      exact .blockAttesterSlashing (keep _ mem (by simp)) root held carried ok
    | attestation mem ok => exact .attestation (keep _ mem (by simp)) ok
    | attesterSlashing allowed _ => exact (closed allowed.2).elim
    | payloadAttestation mem ok => exact .payloadAttestation (keep _ mem (by simp)) ok
    | envelope mem ok => exact .envelope (keep _ mem (by simp)) ok
  exact ⟨transfer fun _ mem ne => mem.resolve_left ne, transfer fun _ mem _ => .inr mem⟩

/-- A move of the store leads from a reachable store to a reachable store. -/
theorem Handles.reachable {checks : SignatureChecks} {sources : BlockSources preset fork}
    {time : ℕ} {view : Set (Message preset fork)} {store after : Store preset fork}
    (handles : Handles config checks sources time view store after)
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    Store.Reachable config anchorState anchorBlock after := by
  cases handles with
  | tick _ _ ticked => exact reachable.tick ticked
  | block _ added => exact reachable.block added
  | blockAttestation _ _ _ _ attested => exact reachable.attestation attested
  | blockAttesterSlashing _ _ _ _ slashed => exact reachable.attesterSlashing slashed
  | attestation _ attested => exact reachable.attestation attested
  | attesterSlashing _ slashed => exact reachable.attesterSlashing slashed
  | payloadAttestation _ voted => exact reachable.payloadAttestation voted
  | envelope _ accepted => exact reachable.envelope accepted

/-- A move of the store keeps the state of each checkpoint, at every fork.

Only an attestation adds a state, and no move removes one. -/
theorem Handles.checkpointStates_of_found {checks : SignatureChecks}
    {sources : BlockSources preset fork} {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset fork}
    (handles : Handles config checks sources time view store after)
    {checkpoint : Checkpoint} {state : BeaconState preset fork}
    (found : store.checkpointStates[checkpoint]? = some state) :
    after.checkpointStates[checkpoint]? = some state := by
  cases handles with
  | tick _ _ step => exact (Store.onTick_checkpointStates_latestMessages step).1 ▸ found
  | block _ step => exact (Store.onBlock_checkpointStates_latestMessages step).1 ▸ found
  | blockAttestation _ _ _ _ step => exact Store.onAttestation_checkpointStates_of_found step found
  | blockAttesterSlashing _ _ _ _ step =>
    exact (Store.onAttesterSlashing_checkpointStates_latestMessages step).1 ▸ found
  | attestation _ step => exact Store.onAttestation_checkpointStates_of_found step found
  | attesterSlashing _ step =>
    exact (Store.onAttesterSlashing_checkpointStates_latestMessages step).1 ▸ found
  | payloadAttestation _ step =>
    obtain ⟨_, _, same⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes step
    rw [same]
    exact found
  | envelope _ step =>
    obtain ⟨_, same⟩ := Store.onExecutionPayloadEnvelope_changes step
    rw [same]
    exact found

/-- Once a store admits a block, every later event retains it. -/
theorem Execution.blocks_of_le {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {u : ν} {n k : ℕ} (later : n ≤ k) {root : Root} {block : BeaconBlock preset fork}
    (found : ((e.world n).state u).blocks[root]? = some block) :
    ((e.world k).state u).blocks[root]? = some block := by
  induction k, later using Nat.le_induction with
  | base => exact found
  | succ k _ ih =>
    rcases e.state_succ k u with same | ⟨_, moved⟩
    · exact same ▸ ih
    · cases moved with
      | tick _ _ step => exact (Store.onTick_frame step).2.2.1 ▸ ih
      | block _ step => exact Store.onBlock_blocks_of_found step ih
      | blockAttestation _ _ _ _ step => exact (Store.onAttestation_frame step).2.1 ▸ ih
      | blockAttesterSlashing _ _ _ _ step => exact (Store.onAttesterSlashing_frame step).2.1 ▸ ih
      | attestation _ step => exact (Store.onAttestation_frame step).2.1 ▸ ih
      | attesterSlashing _ step => exact (Store.onAttesterSlashing_frame step).2.1 ▸ ih
      | payloadAttestation _ step =>
        exact (Store.onPayloadAttestationMessage_onlyPtcVotes step).frame.2.1 ▸ ih
      | envelope _ step => exact (Store.onExecutionPayloadEnvelope_frame step).2.1 ▸ ih

/-- A held block's epoch is the same at a later event. -/
theorem Execution.getBlockEpoch_of_le {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- An execution `e` of the fork choice, with the set `J` of honest validators.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- A validator `u`, and a count `k` of events at least the count `n`.
    {u : ν} {n k : ℕ} (later : n ≤ k)
    {root : Root} {epoch : Epoch}
    -- After the first `n` events, the store of `u` reads `epoch` as the epoch of the block `root`.
    (read : ((e.world n).state u).getBlockEpoch root = .ok epoch) :
    -- After the first `k` events, it reads the same epoch.
    ((e.world k).state u).getBlockEpoch root = .ok epoch := by
  unfold Store.getBlockEpoch at read ⊢
  simp only [bind_ok_iff] at read
  obtain ⟨block, found, rest⟩ := read
  rw [Store.block_ok_iff.mpr (e.blocks_of_le later (Store.block_ok_iff.mp found))]
  exact rest

/-- An ancestor test of a store holds at every later event. -/
theorem Execution.isAncestor_of_le {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {u : ν} {n k : ℕ} (later : n ≤ k) {node ancestor : ForkChoiceNode}
    (descends : ((e.world n).state u).isAncestor node ancestor = .ok true) :
    ((e.world k).state u).isAncestor node ancestor = .ok true := by
  have blocks {root : Root} {block : BeaconBlock preset fork}
      (found : ((e.world n).state u).blocks[root]? = some block) :
      ((e.world k).state u).blocks[root]? = some block :=
    e.blocks_of_le later found
  unfold Store.isAncestor at descends ⊢
  simp only [bind_ok_iff] at descends
  obtain ⟨block, found, reached, walk, rest⟩ := descends
  have held := blocks (Store.block_ok_iff.mp found)
  simp only [Store.block_ok_iff.mpr held, Store.getAncestor_of_blocks blocks walk, bind,
    Except.bind]
  exact rest

/-- From Gloas, a payload verified by a node stays verified through later fork-choice events. -/
theorem Execution.isPayloadVerified_of_le {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    -- The execution fixes the fork, the checks and the sources of blocks.
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- Compare two events of the same node in order.
    {u : ν} {n k : ℕ} (later : n ≤ k) {gloas : .glamsterdam ≤ fork} {root : Root}
    -- The node has verified the payload at this root.
    (verified : ((e.world n).state u).isPayloadVerified gloas root = true) :
    -- The later store still marks the payload as verified.
    ((e.world k).state u).isPayloadVerified gloas root = true := by
  induction k, later using Nat.le_induction with
  | base => exact verified
  | succ k _ ih =>
    rcases e.state_succ k u with same | ⟨_, moved⟩
    · exact same ▸ ih
    -- Only an envelope writes to the payload map, and a write keeps the root verified.
    have kept (eq : ((e.world (k + 1)).state u).payloads gloas =
        ((e.world k).state u).payloads gloas) :
        ((e.world (k + 1)).state u).isPayloadVerified gloas root = true := by
      unfold Store.isPayloadVerified
      rw [eq]
      exact ih
    cases moved with
    | tick _ _ step => exact kept (Store.onTick_payloads step gloas)
    | block _ step => exact kept (Store.onBlock_payloads step gloas)
    | blockAttestation _ _ _ _ step | attestation _ step =>
      exact kept (Store.onAttestation_payloads step gloas)
    | blockAttesterSlashing _ _ _ _ step | attesterSlashing _ step =>
      exact kept (Store.onAttesterSlashing_payloads step gloas)
    | payloadAttestation _ step =>
      obtain ⟨_, _, same⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes step
      exact kept (by rw [same])
    | envelope _ step =>
      exact (Store.onExecutionPayloadEnvelope_isPayloadVerified_iff step root).mpr (.inl ih)

/-- A move of the store keeps each checkpoint, or moves it to one at a greater epoch. -/
theorem Handles.checkpointsAdvance {checks : SignatureChecks}
    {sources : BlockSources preset fork} {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset fork}
    (handles : Handles config checks sources time view store after) :
    store.CheckpointsAdvance after := by
  cases handles with
  | tick _ _ ticked => exact (Store.onTick_frame ticked).2.1
  | block _ added => exact Store.onBlock_checkpointsAdvance added
  | blockAttestation _ _ _ _ attested => exact (Store.onAttestation_frame attested).1
  | blockAttesterSlashing _ _ _ _ slashed => exact (Store.onAttesterSlashing_frame slashed).1
  | attestation _ attested => exact (Store.onAttestation_frame attested).1
  | attesterSlashing _ slashed => exact (Store.onAttesterSlashing_frame slashed).1
  | payloadAttestation _ voted =>
    exact (Store.onPayloadAttestationMessage_onlyPtcVotes voted).frame.1
  | envelope _ accepted => exact (Store.onExecutionPayloadEnvelope_frame accepted).1

/-- Realized checkpoint epochs never decrease along an execution. -/
theorem Execution.checkpointsAdvance_of_le {ν κ : Type*} [DecidableEq ν]
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    (u : ν) {n k : ℕ} (later : n ≤ k) :
    ((e.world n).state u).CheckpointsAdvance ((e.world k).state u) := by
  induction k, later using Nat.le_induction with
  | base => exact Store.CheckpointsAdvance.refl _
  | succ k _ ih =>
    rcases e.state_succ k u with same | ⟨_, moved⟩
    · exact same ▸ ih
    · exact ih.trans moved.checkpointsAdvance

/-- A move of the store never lowers the unrealized justified epoch. -/
private theorem Handles.unrealizedJustified_epoch_le {checks : SignatureChecks}
    {sources : BlockSources preset fork} {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset fork}
    (handles : Handles config checks sources time view store after) :
    store.unrealizedJustifiedCheckpoint.epoch ≤ after.unrealizedJustifiedCheckpoint.epoch := by
  have same {moved : Store preset fork} (frame : Store.SameCheckpoints store moved) :
      store.unrealizedJustifiedCheckpoint.epoch ≤ moved.unrealizedJustifiedCheckpoint.epoch := by
    rw [frame.unrealizedJustified]
    exact UInt64.le_refl _
  cases handles with
  | tick _ _ ticked =>
    rw [(Store.onTick_unrealizedJustifiedCheckpoint ticked).1]
    exact UInt64.le_refl _
  | block _ added => exact (Store.onBlock_unrealized_epoch_le added).1
  | blockAttestation _ _ _ _ attested => exact same (Store.onAttestation_frame attested).2.2.2.1
  | blockAttesterSlashing _ _ _ _ slashed =>
    exact same (Store.onAttesterSlashing_frame slashed).2.2.2.1
  | attestation _ attested => exact same (Store.onAttestation_frame attested).2.2.2.1
  | attesterSlashing _ slashed => exact same (Store.onAttesterSlashing_frame slashed).2.2.2.1
  | payloadAttestation _ voted =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact UInt64.le_refl _
  | envelope _ accepted =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact UInt64.le_refl _

/-- Unrealized justified epochs never decrease along an execution. -/
theorem Execution.unrealizedJustified_epoch_le_of_le {ν κ : Type*} [DecidableEq ν]
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- An execution `e` of the fork choice, with the set `J` of honest validators.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- A validator `u`, and a count `k` of events at least the count `n`.
    (u : ν) {n k : ℕ} (later : n ≤ k) :
    -- After the first `n` events, the unrealized justified epoch of `u` is at most that after `k`.
    ((e.world n).state u).unrealizedJustifiedCheckpoint.epoch ≤
      ((e.world k).state u).unrealizedJustifiedCheckpoint.epoch := by
  induction k, later using Nat.le_induction with
  | base => exact UInt64.le_refl _
  | succ k _ ih =>
    rcases e.state_succ k u with same | ⟨_, moved⟩
    · exact same ▸ ih
    · exact UInt64.le_trans ih moved.unrealizedJustified_epoch_le

/-- An honest store's unrealized justified epoch is at least the anchor store's. -/
theorem Execution.anchor_unrealized_le {ν κ : Type*} [DecidableEq ν]
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- An execution `e` of the fork choice, with the set `J` of honest validators.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- Each honest store starts as the store `anchor`.
    {anchor : Store preset fork} (start : ∀ w ∈ J, e.start w = anchor)
    -- The validator `u` is honest.
    {u : ν} (honest : u ∈ J)
    -- A count of events.
    (k : ℕ) :
    -- The unrealized justified epoch of `anchor` is at most that of `u` after the first `k` events.
    anchor.unrealizedJustifiedCheckpoint.epoch ≤
      ((e.world k).state u).unrealizedJustifiedCheckpoint.epoch := by
  have later := e.unrealizedJustified_epoch_le_of_le u (Nat.zero_le k)
  simpa [Execution.world_zero, World.initial, start u honest] using later

/-- Store clocks stay between the initial clock and the maximum of it and network time. -/
theorem Execution.clock_bounds {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- An execution `e` of the fork choice, with the set `J` of honest validators.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- Any validator `v`, honest or not, since the model never moves a store that is not honest.
    (v : ν)
    -- A count of events.
    (i : ℕ) :
    -- After the first `i` events, the store of `v` keeps its time of genesis.
    ((e.world i).state v).genesisTimeMs = (e.start v).genesisTimeMs ∧
      -- Its clock is at least its clock at the start.
      (e.start v).timeMs ≤ ((e.world i).state v).timeMs ∧
      -- Its clock is at most the larger of its clock at the start and the time of the world.
      ((e.world i).state v).timeMs.toNat ≤ max (e.start v).timeMs.toNat (e.world i).time := by
  have bounds {time : ℕ} {view} {s t : Store preset fork}
      (h : Handles config checks sources time view s t) :
      t.genesisTimeMs = s.genesisTimeMs ∧ s.timeMs ≤ t.timeMs ∧
        t.timeMs.toNat ≤ max s.timeMs.toNat time := by
    have same (h : Store.SameClock s t) :
        t.genesisTimeMs = s.genesisTimeMs ∧ s.timeMs ≤ t.timeMs ∧
          t.timeMs.toNat ≤ max s.timeMs.toNat time := by
      rw [h.1, h.2]
      exact ⟨rfl, UInt64.le_refl _, Nat.le_max_left _ _⟩
    cases h with
    | tick le fits tick =>
      have g : t.genesisTimeMs = s.genesisTimeMs := by
        unfold Store.onTick at tick
        simp only [bind_ok_iff] at tick
        obtain ⟨_, _, _, catchup, perSlot⟩ := tick
        exact (Store.onTickPerSlot_frame perSlot).2.1.trans (Store.tickToSlot_frame catchup).1
      have tm : t.timeMs.toNat = time := by
        rw [(Store.onTick_frame tick).1]
        exact UInt64.toNat_ofNat_of_lt' fits
      exact ⟨g, UInt64.le_iff_toNat_le.mpr (tm ▸ le), by rw [tm]; omega⟩
    | block _ h => exact same (Store.onBlock_sameClock h)
    | blockAttestation _ _ _ _ h => exact same (Store.onAttestation_sameClock h)
    | blockAttesterSlashing _ _ _ _ h => exact same (Store.onAttesterSlashing_sameClock h)
    | attestation _ h => exact same (Store.onAttestation_sameClock h)
    | attesterSlashing _ h => exact same (Store.onAttesterSlashing_sameClock h)
    | payloadAttestation _ h => exact same (Store.onPayloadAttestationMessage_sameClock h)
    | envelope _ h => exact same (Store.onExecutionPayloadEnvelope_sameClock h)
  induction i with
  | zero => exact ⟨rfl, UInt64.le_refl _, Nat.le_max_left _ _⟩
  | succ i ih =>
    have time := e.monotone_time (Nat.le_succ i)
    change (e.world i).time ≤ (e.world (i+1)).time at time
    rcases e.state_succ i v with eq | ⟨_, move⟩
    · rw [eq]
      exact ⟨ih.1, ih.2.1, by omega⟩
    · have h := bounds move
      exact ⟨h.1.trans ih.1, UInt64.le_trans ih.2.1 h.2.1, by omega⟩

/-- A move of the store keeps its time of genesis, and never sets its clock back. -/
theorem Handles.clock {checks : SignatureChecks} {sources : BlockSources preset fork}
    {time : ℕ} {view : Set (Message preset fork)} {store after : Store preset fork}
    -- The store takes one move.
    (handles : Handles config checks sources time view store after) :
    -- The store keeps the same genesis time.
    after.genesisTimeMs = store.genesisTimeMs ∧
      -- Its clock never goes back.
      store.timeMs ≤ after.timeMs ∧
      -- If the store reads a slot before the move, it reads that slot or a later one after it.
      ∀ slot, store.getCurrentSlot config = .ok slot →
        ∃ later, after.getCurrentSlot config = .ok later ∧ slot ≤ later := by
  have same (clock : Store.SameClock store after) :
      after.genesisTimeMs = store.genesisTimeMs ∧ store.timeMs ≤ after.timeMs ∧
        ∀ slot, store.getCurrentSlot config = .ok slot →
          ∃ later, after.getCurrentSlot config = .ok later ∧ slot ≤ later := by
    refine ⟨clock.2, clock.1 ▸ UInt64.le_refl _, fun slot slotOk => ⟨slot, ?_, UInt64.le_refl _⟩⟩
    rw [clock.getCurrentSlot, slotOk]
  cases handles with
  | tick le fits step =>
    have forward : store.timeMs ≤ time.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' fits]
      exact le
    refine ⟨?_, (Store.onTick_frame step).1 ▸ forward, fun slot slotOk =>
      Store.exists_getCurrentSlot_onTick_ge forward step slotOk⟩
    unfold Store.onTick at step
    simp only [bind_ok_iff] at step
    obtain ⟨_, _, _, caught, ticked⟩ := step
    exact (Store.onTickPerSlot_frame ticked).2.1.trans (Store.tickToSlot_frame caught).1
  | block _ step => exact same (Store.onBlock_sameClock step)
  | blockAttestation _ _ _ _ step => exact same (Store.onAttestation_sameClock step)
  | blockAttesterSlashing _ _ _ _ step => exact same (Store.onAttesterSlashing_sameClock step)
  | attestation _ step => exact same (Store.onAttestation_sameClock step)
  | attesterSlashing _ step => exact same (Store.onAttesterSlashing_sameClock step)
  | payloadAttestation _ step => exact same (Store.onPayloadAttestationMessage_sameClock step)
  | envelope _ step => exact same (Store.onExecutionPayloadEnvelope_sameClock step)

/-- Along an execution, a store keeps its time of genesis, and never sets its clock back. -/
theorem Execution.clock_of_le {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- A fork choice execution, with the set `J` of honest nodes.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- A node and two events.
    (u : ν) {j k : ℕ}
    -- Event k is at or after event j.
    (le : j ≤ k) :
    -- The store keeps the same genesis time.
    ((e.world k).state u).genesisTimeMs = ((e.world j).state u).genesisTimeMs ∧
      -- Its clock never goes back.
      ((e.world j).state u).timeMs ≤ ((e.world k).state u).timeMs ∧
      -- If the store reads a slot at j, it reads that slot or a later one at k.
      ∀ slot, ((e.world j).state u).getCurrentSlot config = .ok slot →
        ∃ later, ((e.world k).state u).getCurrentSlot config = .ok later ∧ slot ≤ later := by
  induction k, le using Nat.le_induction with
  | base => exact ⟨rfl, UInt64.le_refl _, fun slot ok => ⟨slot, ok, UInt64.le_refl _⟩⟩
  | succ k _ ih =>
    obtain ⟨genesis, forward, slots⟩ := ih
    rcases e.state_succ k u with same | ⟨-, moved⟩
    · rw [same]
      exact ⟨genesis, forward, slots⟩
    obtain ⟨genesis', forward', slots'⟩ := Handles.clock moved
    refine ⟨genesis'.trans genesis, UInt64.le_trans forward forward', fun slot ok => ?_⟩
    obtain ⟨mid, midOk, low⟩ := slots slot ok
    obtain ⟨later, laterOk, high⟩ := slots' mid midOk
    exact ⟨later, laterOk, UInt64.le_trans low high⟩

/-- A newly held block was added by a run of the block handler at an earlier event. -/
theorem Execution.exists_addBlockRun_of_blocks {ν κ : Type*} [DecidableEq ν]
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- An execution `e` of the fork choice, with the set `J` of honest validators.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- A validator `v`, a count `n` of events, a root `r` and a block `b`.
    {v : ν} {n : ℕ} {r : Root} {b : BeaconBlock preset fork}
    -- After the first `n` events, the store of `v` holds `b` under `r`.
    (found : ((e.world n).state v).blocks[r]? = some b) :
    -- The store of `v` at the start holds `b` under `r`.
    (e.start v).blocks[r]? = some b ∨
      -- Or some count `i` of events is less than `n`, with a signed block `sb`.
      ∃ i, i < n ∧ ∃ sb : SignedBeaconBlock preset fork,
        -- After the first `i` events, the view of `v` holds the signed block.
        .block sb ∈ (e.world i).view v ∧
        -- Its message is `b`.
        sb.message = b ∧
        -- Its message has the root `r`.
        SszType.hashTreeRoot sb.message = .ok r ∧
        -- The next event runs the block handler on it, from the store of `v` to the next one.
        Nonempty (Store.AddBlockRun config checks sources sb r ((e.world i).state v)
          ((e.world (i + 1)).state v)) := by
  induction n with
  | zero => exact .inl found
  | succ n ih =>
    by_cases held : ((e.world n).state v).blocks[r]? = some b
    · rcases ih held with old | ⟨i, lt, rest⟩
      · exact .inl old
      · exact .inr ⟨i, Nat.lt_trans lt (Nat.lt_succ_self n), rest⟩
    have frames {s t : Store preset fork} (h : t.blocks = s.blocks)
        (old : s = (e.world n).state v) (new : t = (e.world (n + 1)).state v) : False := by
      subst s
      subst t
      exact held (h ▸ found)
    rcases e.state_succ n v with same | ⟨_, moved⟩
    · exact False.elim (held (same ▸ found))
    generalize next : (e.world (n + 1)).state v = after at moved found
    cases moved with
    | tick _ _ h => exact False.elim (frames (Store.onTick_frame h).2.2.1 rfl next.symm)
    | blockAttestation _ _ _ _ h =>
      exact False.elim (frames (Store.onAttestation_frame h).2.1 rfl next.symm)
    | blockAttesterSlashing _ _ _ _ h =>
      exact False.elim (frames (Store.onAttesterSlashing_frame h).2.1 rfl next.symm)
    | attestation _ h => exact False.elim (frames (Store.onAttestation_frame h).2.1 rfl next.symm)
    | attesterSlashing _ h =>
      exact False.elim (frames (Store.onAttesterSlashing_frame h).2.1 rfl next.symm)
    | payloadAttestation _ h =>
      exact False.elim
        (frames (Store.onPayloadAttestationMessage_onlyPtcVotes h).frame.2.1 rfl next.symm)
    | envelope _ h =>
      exact False.elim (frames (Store.onExecutionPayloadEnvelope_frame h).2.1 rfl next.symm)
    | @block sb mem blockOk =>
      have bf := found
      rcases Store.onBlock_cases blockOk with same | ⟨q, hash, -, -, ⟨run⟩⟩
      · exact False.elim (held (same ▸ bf))
      rw [run.blocks, getElem?_insert_root] at bf
      by_cases eq : q = r
      · subst q
        simp only [↓reduceIte, Option.some.injEq] at bf
        exact .inr ⟨n, Nat.lt_succ_self n, sb, mem, bf, hash, ⟨next ▸ run⟩⟩
      · simp only [eq, ↓reduceIte] at bf
        exact False.elim (held bf)

/-- A newly held block passed validation at an earlier event of the execution. -/
theorem Execution.exists_validated_of_blocks {ν κ : Type*} [DecidableEq ν]
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- An execution `e` of the fork choice, with the set `J` of honest validators.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- A validator `v`, a count `n` of events, a root `r` and a block `b`.
    {v : ν} {n : ℕ} {r : Root} {b : BeaconBlock preset fork}
    -- After the first `n` events, the store of `v` holds `b` under `r`.
    (found : ((e.world n).state v).blocks[r]? = some b) :
    -- The store of `v` at the start holds `b` under `r`.
    (e.start v).blocks[r]? = some b ∨
      -- Or some count `i` of events is less than `n`, with a signed block `sb`.
      ∃ i, i < n ∧ ∃ sb post,
        -- After the first `i` events, the view of `v` holds the signed block.
        .block sb ∈ (e.world i).view v ∧
        -- Its message is `b`.
        sb.message = b ∧
        -- Its message has the root `r`.
        SszType.hashTreeRoot sb.message = .ok r ∧
        -- The checks of the block pass on the store of `v` there, with the state `post`.
        ((e.world i).state v).validateOnBlock config checks sources sb r = .ok post := by
  rcases e.exists_addBlockRun_of_blocks found with old | ⟨i, lt, sb, mem, msg, hash, ⟨run⟩⟩
  · exact .inl old
  · exact .inr ⟨i, lt, sb, run.state, mem, msg, hash, run.validOk⟩

/-- A store that is reachable from the anchor at the start stays reachable. -/
theorem Execution.reachable_of_start {ν κ : Type*} [DecidableEq ν] {config : Config}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- An execution `e` of the fork choice, with the set `J` of honest validators.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- The anchor state, the anchor block and a validator `v`.
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork} {v : ν}
    -- The handlers build the store of `v` at the start from the anchor.
    (start : Store.Reachable config anchorState anchorBlock (e.start v))
    -- A count of events.
    (i : ℕ) :
    -- After the first `i` events, the handlers build the store of `v` from the anchor.
    Store.Reachable config anchorState anchorBlock ((e.world i).state v) := by
  induction i with
  | zero => exact start
  | succ i ih =>
    rcases e.state_succ i v with same | ⟨_, moved⟩
    · exact same ▸ ih
    · exact moved.reachable ih

/-- Along an execution, the store of each honest validator stays reachable from the anchor.

The stores of the honest validators must be reachable at the start. -/
theorem Execution.reachable {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    (start : ∀ v ∈ J, Store.Reachable config anchorState anchorBlock (e.start v)) (n : ℕ) :
    ∀ v ∈ J, Store.Reachable config anchorState anchorBlock ((e.world n).state v) :=
  fun v honest => e.reachable_of_start (start v honest) n

/-- A move of an honest validator keeps its store reachable with a forward clock. -/
theorem Handles.forwardReachable {checks : SignatureChecks} {sources : BlockSources preset fork}
    {time : ℕ} {view : Set (Message preset fork)} {store after : Store preset fork}
    (handles : Handles config checks sources time view store after)
    (forward : Store.ForwardReachable config anchorState anchorBlock store) :
    Store.ForwardReachable config anchorState anchorBlock after := by
  cases handles with
  | tick le lt ticked =>
    refine forward.tick ?_ ticked
    rw [UInt64.le_iff_toNat_le, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' lt]
    exact le
  | block _ added => exact forward.block added
  | blockAttestation _ _ _ _ attested => exact forward.attestation attested
  | blockAttesterSlashing _ _ _ _ slashed => exact forward.attesterSlashing slashed
  | attestation _ attested => exact forward.attestation attested
  | attesterSlashing _ slashed => exact forward.attesterSlashing slashed
  | payloadAttestation _ voted => exact forward.payloadAttestation voted
  | envelope _ accepted => exact forward.envelope accepted

/-- Along an execution, the store of each honest validator stays reachable with a forward clock.

The stores of the honest validators must be reachable with a forward clock at the start. -/
theorem Execution.forwardReachable {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    (start : ∀ v ∈ J, Store.ForwardReachable config anchorState anchorBlock (e.start v)) (n : ℕ) :
    ∀ v ∈ J, Store.ForwardReachable config anchorState anchorBlock ((e.world n).state v) :=
  e.state_induction start (fun _ _ _ _ _ _ forward moved => moved.forwardReachable forward) n

/-- A move of an honest validator keeps its store built with the setting of the checks of the model.

The clock of that store also stays forward. -/
theorem Handles.forwardReachableWith {checks : SignatureChecks}
    {sources : BlockSources preset fork} {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset fork}
    (handles : Handles config checks sources time view store after)
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store) :
    Store.ForwardReachableWith config checks anchorState anchorBlock after := by
  cases handles with
  | tick le lt ticked =>
    refine reached.tick ?_ ticked
    rw [UInt64.le_iff_toNat_le, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' lt]
    exact le
  | block _ added => exact reached.block added
  | blockAttestation _ _ _ _ attested => exact reached.attestation attested
  | blockAttesterSlashing _ _ _ _ slashed => exact reached.attesterSlashing slashed
  | attestation _ attested => exact reached.attestation attested
  | attesterSlashing _ slashed => exact reached.attesterSlashing slashed
  | payloadAttestation _ voted => exact reached.payloadAttestation voted
  | envelope _ accepted => exact reached.envelope accepted

/-- Along an execution, each honest store stays built with the setting of checks of the model. -/
theorem Execution.forwardReachableWith {ν κ : Type*} [DecidableEq ν] {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    -- An execution `e` of the fork choice, with the set `J` of honest validators.
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    -- At the start, honest stores are built from the anchor with those checks and forward clocks.
    (start : ∀ v ∈ J, Store.ForwardReachableWith config checks anchorState anchorBlock (e.start v))
    -- A count of events.
    (n : ℕ) :
    -- After the first `n` events, each honest store is still built that way.
    ∀ v ∈ J, Store.ForwardReachableWith config checks anchorState anchorBlock
      ((e.world n).state v) :=
  e.state_induction start (fun _ _ _ _ _ _ reached moved => moved.forwardReachableWith reached) n

/-- A store can start from a mainnet state at slot zero and a block with the root of that state.

From Gloas the state and the body of the block must be sized, so that both have roots.

Other presets are not covered.
-/
theorem exists_getForkchoiceStore (config : Config) {state : BeaconState .mainnet fork}
    (zero : state.slot = 0) (block : BeaconBlock .mainnet fork)
    (stateSized : .glamsterdam ≤ fork → SszType.Sized state)
    (bodySized : .glamsterdam ≤ fork → SszType.Sized block.body) :
    ∃ stateRoot store, SszType.hashTreeRoot state = .ok stateRoot ∧
      getForkchoiceStore config state { block with stateRoot } = .ok store := by
  have : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat := ⟨by decide⟩
  -- Before Gloas the preset bounds every count of the state and of the body.
  have stateSized : SszType.Sized state :=
    if before : fork < .glamsterdam then BeaconState.sized_of_lt before state
    else stateSized (Nat.le_of_not_lt before)
  have bodySized : SszType.Sized block.body :=
    if before : fork < .glamsterdam then BeaconBlockBody.sized_of_lt before block.body
    else bodySized (Nat.le_of_not_lt before)
  obtain ⟨stateRoot, rooted⟩ := SszType.hashTreeRoot_total stateSized
  obtain ⟨blockRoot, blockRooted⟩ := SszType.hashTreeRoot_total
    (BeaconBlock.sized_of_body (block := ({ block with stateRoot } : BeaconBlock .mainnet fork))
      bodySized)
  have time : computeTimeAtSlotMs config (secondsToMilliseconds state.genesisTime) state.slot =
      .ok (secondsToMilliseconds state.genesisTime) := by
    have fits := UInt64.toNat_lt (secondsToMilliseconds state.genesisTime)
    simp [computeTimeAtSlotMs, zero, Uint64.mulChecked, Uint64.addChecked, bind, Except.bind,
      fits]
  refine ⟨stateRoot, ?_⟩
  simp only [true_and, getForkchoiceStore, rooted, blockRooted, time, Except.mapError, bind,
    Except.bind, ne_eq, not_true_eq_false, ite_false]
  exact ⟨_, rfl⟩

/-- A store ticks to a time in its current slot by setting its clock to that time alone. -/
theorem onTick_sameSlot {store : Store preset fork} {slot : Slot} {timeMs : UInt64}
    (current : store.getCurrentSlot config = .ok slot)
    (slotted : computeSlotAtTimeMs config store.genesisTimeMs timeMs = .ok slot) :
    store.onTick config timeMs = .ok { store with timeMs } := by
  have caught : Store.tickToSlot config store slot = .ok store := by
    rw [Store.tickToSlot]
    simp [current, bind, Except.bind, pure, Except.pure]
  have later : ({ store with timeMs } : Store preset fork).getCurrentSlot config = .ok slot := by
    simp [Store.getCurrentSlot, slotted, Except.mapError]
  have ticked : store.onTickPerSlot config timeMs = .ok { store with timeMs } := by
    simp [Store.onTickPerSlot, current, later, computeSlotsSinceEpochStart,
      computeStartSlotAtEpoch_computeEpochAtSlot, bind, Except.bind, pure, Except.pure,
      Except.mapError]
  simp [Store.onTick, slotted, caught, ticked, Except.mapError, bind, Except.bind]

/-- A store whose clock has a slot ticks to its own time and stays as it is. -/
theorem onTick_timeMs {store : Store preset fork} {slot : Slot}
    (current : store.getCurrentSlot config = .ok slot) :
    store.onTick config store.timeMs = .ok store := by
  have slotted : computeSlotAtTimeMs config store.genesisTimeMs store.timeMs = .ok slot := by
    unfold Store.getCurrentSlot at current
    cases computed : computeSlotAtTimeMs config store.genesisTimeMs store.timeMs with
    | error e => simp [computed, Except.mapError] at current
    | ok s => simpa [computed, Except.mapError] using current
  exact onTick_sameSlot current slotted

/-- A store built from an anchor can tick to its own time, when slots last a positive time.

So an honest validator can move from such a store, whatever its view. -/
theorem Handles.tick_anchor {checks : SignatureChecks} {sources : BlockSources preset fork}
    {store : Store preset fork} (positive : 0 < config.SLOT_DURATION_MS)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (view : Set (Message preset fork)) :
    Handles config checks sources store.timeMs.toNat view store store := by
  refine .tick le_rfl (UInt64.toNat_lt _) ?_
  have round : store.timeMs.toNat.toUInt64 = store.timeMs :=
    UInt64.toNat_inj.mp (by simp)
  rw [round]
  exact onTick_timeMs (getCurrentSlot_getForkchoiceStore positive anchored)

/-- Honest validators that run the fork choice have an execution where a block reaches all. -/
theorem exists_forkChoice_execution {ν κ : Type*} [DecidableEq ν] (checks : SignatureChecks)
    (sources : BlockSources preset fork) {store : Store preset fork}
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The store `store` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    -- The validator `v` is honest, and `signed` is any signed block.
    {J : Set ν} {v : ν} (honest : v ∈ J) (signed : SignedBeaconBlock preset fork) {Δ : ℕ}
    -- The delay `Δ` is positive.
    (positive : 0 < Δ) :
    -- Some execution has no message with a signed statement, so unforgeability asks nothing.
    ∃ e : Execution (forkChoice config checks sources (fun _ => (∅ : Set (ν × κ)))
        -- In it, an honest validator may send only the block `signed`.
        fun _ _ _ _ m => m = .block signed) J,
      -- The clock starts at the time of the store built from the anchor.
      e.startTime = store.timeMs.toNat ∧
      -- Each validator starts from that store.
      e.start = (fun _ => store) ∧
      -- An honest validator sends the block from an empty view, as the protocol allows.
      e.events 0 = .send v (.block signed) ∧
      -- Two events later, the clock is as at the start.
      (e.world 2).time = store.timeMs.toNat ∧
      -- The stores are then as at the start.
      (e.world 2).state = (fun _ => store) ∧
      -- Every validator then has the block in its view.
      (∀ u, .block signed ∈ (e.world 2).view u) ∧
      -- There the honest validator may also move to its own store, as slots last a positive time.
      Allowed (forkChoice config checks sources (fun _ => (∅ : Set (ν × κ)))
        fun _ _ _ _ m => m = .block signed) J (e.world 2) (.move v store) ∧
      -- The execution is partially synchronous for every GST and every positive delay.
      (∀ GST, e.PartiallySynchronous GST Δ) ∧
      -- The stores stay reachable.
      ∀ n, ∀ u ∈ J, Store.Reachable config anchorState anchorBlock ((e.world n).state u) := by
  obtain ⟨e, startTime, start, sends, time, states, delivered, sync⟩ :=
    exists_partiallySynchronous
      (P := forkChoice config checks sources (fun _ => (∅ : Set (ν × κ)))
        fun _ _ _ _ m => m = .block signed) (time := store.timeMs.toNat)
      (state := fun _ => store) honest rfl (fun _ none => none.elim) positive
  refine ⟨e, startTime, start, sends, time, states, delivered, ⟨honest, ?_⟩, sync,
    e.reachable fun u _ => ?_⟩
  · show Handles config checks sources (e.world 2).time ((e.world 2).view v)
      ((e.world 2).state v) store
    rw [time, states]
    exact Handles.tick_anchor slots anchored _
  rw [start]
  exact .anchor anchored

end EthLib.Consensus.Models.Network
