module

public import EthLib.Consensus.Proofs.ForkChoice.Handlers

/-!
# Proofs: the stores that the handlers reach, and rules for their facts

A store is reachable when the handlers build it from an anchor.

A fact holds at every such store when it holds at the anchor and passes through each step.

Every step but a block keeps the blocks and their states, and lowers no epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

/-- A step that keeps the blocks and their states, and lowers neither checkpoint epoch.

Each step of a reachable store but a block is such a step. -/
structure QuietStep (store after : Store preset fork) : Prop where
  /-- The step keeps the blocks. -/
  blocks : after.blocks = store.blocks
  /-- The step keeps the states of the blocks. -/
  blockStates : after.blockStates = store.blockStates
  /-- Each of the two checkpoints stays, or moves to a later epoch. -/
  checkpointsAdvance : store.CheckpointsAdvance after

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store after : Store preset fork}

/-- A tick is a quiet step. -/
theorem QuietStep.of_onTick {timeMs : UInt64} (ticked : store.onTick config timeMs = .ok after) :
    QuietStep store after :=
  have frame := onTick_frame ticked
  ⟨frame.2.2.1, frame.2.2.2, frame.2.1⟩

/-- An attestation is a quiet step. -/
theorem QuietStep.of_onAttestation {checks : SignatureChecks}
    {attestation : Attestation preset fork} {isFromBlock : Bool}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    QuietStep store after :=
  have frame := onAttestation_frame attested
  ⟨frame.2.1, frame.2.2.1, frame.1⟩

/-- An attester slashing is a quiet step. -/
theorem QuietStep.of_onAttesterSlashing {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    QuietStep store after :=
  have frame := onAttesterSlashing_frame slashed
  ⟨frame.2.1, frame.2.2.1, frame.1⟩

/-- From Gloas, a vote of a member of the payload committee is a quiet step. -/
theorem QuietStep.of_onPayloadAttestationMessage {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    (voted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    QuietStep store after :=
  have frame := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
  ⟨frame.2.1, frame.2.2, frame.1⟩

/-- From Gloas, a signed envelope is a quiet step. -/
theorem QuietStep.of_onExecutionPayloadEnvelope {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    QuietStep store after :=
  have frame := onExecutionPayloadEnvelope_frame accepted
  ⟨frame.2.1, frame.2.2, frame.1⟩

/-- A store that the handlers build from an anchor block and the state after it.

A store with a forward clock has the same cases, with a tick that never sets the time back. -/
inductive Reachable (config : Config) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) : Store preset fork → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset fork} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      Reachable config anchorState anchorBlock store
  /-- The store after a tick. -/
  | tick {store after : Store preset fork} {timeMs : UInt64} :
    Reachable config anchorState anchorBlock store → store.onTick config timeMs = .ok after →
      Reachable config anchorState anchorBlock after
  /-- The store after a signed block. -/
  | block {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} :
    Reachable config anchorState anchorBlock store →
      store.onBlock config checks sources signed = .ok after →
      Reachable config anchorState anchorBlock after
  /-- The store after an attestation, from the wire or from a block. -/
  | attestation {store after : Store preset fork} {checks : SignatureChecks}
      {attestation : Attestation preset fork} {isFromBlock : Bool} :
    Reachable config anchorState anchorBlock store →
      store.onAttestation config checks attestation isFromBlock = .ok after →
      Reachable config anchorState anchorBlock after
  /-- The store after an attester slashing. -/
  | attesterSlashing {store after : Store preset fork} {checks : SignatureChecks}
      {slashing : AttesterSlashing preset fork} :
    Reachable config anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      Reachable config anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee. -/
  | payloadAttestation {store after : Store preset fork} {checks : SignatureChecks}
      {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool} :
    Reachable config anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      Reachable config anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope. -/
  | envelope {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    Reachable config anchorState anchorBlock store →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      Reachable config anchorState anchorBlock after

/-- A store that the handlers build from an anchor, where no tick sets the time back.

It has one case for each case of a reachable store, and only its tick asks more. -/
inductive ForwardReachable (config : Config) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) : Store preset fork → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset fork} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      ForwardReachable config anchorState anchorBlock store
  /-- The store after a tick to a time no earlier than its own. -/
  | tick {store after : Store preset fork} {timeMs : UInt64} :
    -- A tick of the fork choice sets the time of the store, even to an earlier time.
    --
    -- The clock of an honest node only moves forward, so its ticks never go back.
    ForwardReachable config anchorState anchorBlock store → store.timeMs ≤ timeMs →
      store.onTick config timeMs = .ok after → ForwardReachable config anchorState anchorBlock after
  /-- The store after a signed block. -/
  | block {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} :
    ForwardReachable config anchorState anchorBlock store →
      store.onBlock config checks sources signed = .ok after →
      ForwardReachable config anchorState anchorBlock after
  /-- The store after an attestation, from the wire or from a block. -/
  | attestation {store after : Store preset fork} {checks : SignatureChecks}
      {attestation : Attestation preset fork} {isFromBlock : Bool} :
    ForwardReachable config anchorState anchorBlock store →
      store.onAttestation config checks attestation isFromBlock = .ok after →
      ForwardReachable config anchorState anchorBlock after
  /-- The store after an attester slashing. -/
  | attesterSlashing {store after : Store preset fork} {checks : SignatureChecks}
      {slashing : AttesterSlashing preset fork} :
    ForwardReachable config anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      ForwardReachable config anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee. -/
  | payloadAttestation {store after : Store preset fork} {checks : SignatureChecks}
      {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool} :
    ForwardReachable config anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      ForwardReachable config anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope. -/
  | envelope {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    ForwardReachable config anchorState anchorBlock store →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      ForwardReachable config anchorState anchorBlock after

/-- A store that the handlers build from an anchor with one setting of the signature checks.

Every handler runs with the same setting, as on an honest node.

From Electra the epoch step reads it too, so the setting can change the states of the store. -/
inductive ForwardReachableWith (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork) :
    Store preset fork → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset fork} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      ForwardReachableWith config checks anchorState anchorBlock store
  /-- The store after a tick to a time no earlier than its own. -/
  | tick {store after : Store preset fork} {timeMs : UInt64} :
    -- No tick sets its time back, as for a store with a forward clock.
    ForwardReachableWith config checks anchorState anchorBlock store → store.timeMs ≤ timeMs →
      store.onTick config timeMs = .ok after →
      ForwardReachableWith config checks anchorState anchorBlock after
  /-- The store after a signed block. -/
  | block {store after : Store preset fork} {sources : BlockSources preset fork}
      {signed : SignedBeaconBlock preset fork} :
    ForwardReachableWith config checks anchorState anchorBlock store →
      -- A block reads the setting: it skips a deposit for a new key with a bad signature.
      store.onBlock config checks sources signed = .ok after →
      ForwardReachableWith config checks anchorState anchorBlock after
  /-- The store after an attestation, from the wire or from a block. -/
  | attestation {store after : Store preset fork} {attestation : Attestation preset fork}
      {isFromBlock : Bool} :
    ForwardReachableWith config checks anchorState anchorBlock store →
      store.onAttestation config checks attestation isFromBlock = .ok after →
      ForwardReachableWith config checks anchorState anchorBlock after
  /-- The store after an attester slashing. -/
  | attesterSlashing {store after : Store preset fork} {slashing : AttesterSlashing preset fork} :
    ForwardReachableWith config checks anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      ForwardReachableWith config checks anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee. -/
  | payloadAttestation {store after : Store preset fork} {gloas : .glamsterdam ≤ fork}
      {message : PayloadAttestationMessage} {isFromBlock : Bool} :
    ForwardReachableWith config checks anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      ForwardReachableWith config checks anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope. -/
  | envelope {store after : Store preset fork} {sources : BlockSources preset fork}
      {gloas : .glamsterdam ≤ fork} {signed : SignedExecutionPayloadEnvelope preset fork} :
    ForwardReachableWith config checks anchorState anchorBlock store →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      ForwardReachableWith config checks anchorState anchorBlock after

/-- A store that the handlers build from an anchor, with allowed sources for each data check.

The allowed sources are those that a node used: the columns that it got, and those it sampled.

It has the cases of a reachable store, and only the block and the envelope ask more. -/
inductive ReachableWithSources (config : Config) (allowed : BlockSources preset fork → Prop)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork) :
    Store preset fork → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset fork} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      ReachableWithSources config allowed anchorState anchorBlock store
  /-- The store after a tick. -/
  | tick {store after : Store preset fork} {timeMs : UInt64} :
    ReachableWithSources config allowed anchorState anchorBlock store →
      store.onTick config timeMs = .ok after →
      ReachableWithSources config allowed anchorState anchorBlock after
  /-- The store after a signed block. -/
  | block {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} :
    ReachableWithSources config allowed anchorState anchorBlock store →
      -- Before Gloas, the node takes the columns of the block from these sources.
      --
      -- From Gloas the handler of blocks reads no column, so its sources need not be allowed.
      (fork < .glamsterdam → allowed sources) →
      store.onBlock config checks sources signed = .ok after →
      ReachableWithSources config allowed anchorState anchorBlock after
  /-- The store after an attestation, from the wire or from a block. -/
  | attestation {store after : Store preset fork} {checks : SignatureChecks}
      {attestation : Attestation preset fork} {isFromBlock : Bool} :
    ReachableWithSources config allowed anchorState anchorBlock store →
      store.onAttestation config checks attestation isFromBlock = .ok after →
      ReachableWithSources config allowed anchorState anchorBlock after
  /-- The store after an attester slashing. -/
  | attesterSlashing {store after : Store preset fork} {checks : SignatureChecks}
      {slashing : AttesterSlashing preset fork} :
    ReachableWithSources config allowed anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      ReachableWithSources config allowed anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee. -/
  | payloadAttestation {store after : Store preset fork} {checks : SignatureChecks}
      {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool} :
    ReachableWithSources config allowed anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      ReachableWithSources config allowed anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope. -/
  | envelope {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    ReachableWithSources config allowed anchorState anchorBlock store →
      -- The node takes the columns of the payload from these sources.
      allowed sources →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      ReachableWithSources config allowed anchorState anchorBlock after

/-- A store with a forward clock is reachable.

So every result on reachable stores applies to it. -/
theorem ForwardReachable.reachable
    (forward : ForwardReachable config anchorState anchorBlock store) :
    Reachable config anchorState anchorBlock store := by
  induction forward with
  | anchor made => exact .anchor made
  | tick _ _ ticked holds => exact holds.tick ticked
  | block _ added holds => exact holds.block added
  | attestation _ attested holds => exact holds.attestation attested
  | attesterSlashing _ slashed holds => exact holds.attesterSlashing slashed
  | payloadAttestation _ voted holds => exact holds.payloadAttestation voted
  | envelope _ accepted holds => exact holds.envelope accepted

/-- A store built with one setting of the checks has a forward clock. -/
theorem ForwardReachableWith.forwardReachable {checks : SignatureChecks}
    (reached : ForwardReachableWith config checks anchorState anchorBlock store) :
    ForwardReachable config anchorState anchorBlock store := by
  induction reached with
  | anchor made => exact .anchor made
  | tick _ forward ticked holds => exact holds.tick forward ticked
  | block _ added holds => exact holds.block added
  | attestation _ attested holds => exact holds.attestation attested
  | attesterSlashing _ slashed holds => exact holds.attesterSlashing slashed
  | payloadAttestation _ voted holds => exact holds.payloadAttestation voted
  | envelope _ accepted holds => exact holds.envelope accepted

/-- A store built with one setting of the checks is reachable. -/
theorem ForwardReachableWith.reachable {checks : SignatureChecks}
    (reached : ForwardReachableWith config checks anchorState anchorBlock store) :
    Reachable config anchorState anchorBlock store :=
  reached.forwardReachable.reachable

/-- A store built with allowed sources is reachable. -/
theorem ReachableWithSources.reachable {allowed : BlockSources preset fork → Prop}
    (reached : ReachableWithSources config allowed anchorState anchorBlock store) :
    Reachable config anchorState anchorBlock store := by
  induction reached with
  | anchor made => exact .anchor made
  | tick _ ticked holds => exact holds.tick ticked
  | block _ _ added holds => exact holds.block added
  | attestation _ attested holds => exact holds.attestation attested
  | attesterSlashing _ slashed holds => exact holds.attesterSlashing slashed
  | payloadAttestation _ voted holds => exact holds.payloadAttestation voted
  | envelope _ _ accepted holds => exact holds.envelope accepted

/-- Rules that prove a property of every store that the handlers build from an anchor.

The property holds at the anchor store, and passes through each block and each quiet step.

A block counts only under a setting of the signature checks that the predicate allows. -/
structure ReachableRules (config : Config) (allowed : SignatureChecks → Prop)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork)
    (P : Store preset fork → Prop) : Prop where
  /-- The property holds at the store built from the anchor. -/
  anchor : ∀ {store : Store preset fork},
    getForkchoiceStore config anchorState anchorBlock = .ok store → P store
  /-- A block keeps the property, from a reachable store. -/
  block : ∀ {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork},
    allowed checks → Reachable config anchorState anchorBlock store → P store →
      store.onBlock config checks sources signed = .ok after → P after
  /-- A quiet step keeps the property. -/
  quiet : ∀ {store after : Store preset fork}, P store → QuietStep store after → P after

/-- Rules for a property that reads only the blocks and their states. -/
theorem ReachableRules.of_maps {allowed : SignatureChecks → Prop} {P : Store preset fork → Prop}
    -- The property holds at the store built from the anchor.
    (anchor : ∀ {store : Store preset fork},
      getForkchoiceStore config anchorState anchorBlock = .ok store → P store)
    -- A block with allowed checks keeps the property, from a reachable store.
    (block : ∀ {store after : Store preset fork} {checks : SignatureChecks}
        {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork},
      allowed checks → Reachable config anchorState anchorBlock store → P store →
        store.onBlock config checks sources signed = .ok after → P after)
    -- The property passes to any store with the same blocks and the same states.
    (maps : ∀ {store after : Store preset fork}, P store → after.blocks = store.blocks →
      after.blockStates = store.blockStates → P after) :
    -- The property meets the rules, since a quiet step keeps both maps.
    ReachableRules config allowed anchorState anchorBlock P :=
  ⟨anchor, block, fun holds step => maps holds step.blocks step.blockStates⟩

/-- A property with rules under every setting of the checks holds at each reachable store. -/
theorem ReachableRules.reachable {P : Store preset fork → Prop}
    (rules : ReachableRules config (fun _ => True) anchorState anchorBlock P)
    (reachable : Reachable config anchorState anchorBlock store) : P store := by
  induction reachable with
  | anchor made => exact rules.anchor made
  | tick _ ticked holds => exact rules.quiet holds (.of_onTick ticked)
  | block earlier added holds => exact rules.block trivial earlier holds added
  | attestation _ attested holds => exact rules.quiet holds (.of_onAttestation attested)
  | attesterSlashing _ slashed holds => exact rules.quiet holds (.of_onAttesterSlashing slashed)
  | payloadAttestation _ voted holds =>
    exact rules.quiet holds (.of_onPayloadAttestationMessage voted)
  | envelope _ accepted holds =>
    exact rules.quiet holds (.of_onExecutionPayloadEnvelope accepted)

/-- A property with rules under one setting of the checks holds at each store built with it. -/
theorem ReachableRules.forwardReachableWith {checks : SignatureChecks}
    {P : Store preset fork → Prop}
    (rules : ReachableRules config (· = checks) anchorState anchorBlock P)
    (reached : ForwardReachableWith config checks anchorState anchorBlock store) : P store := by
  induction reached with
  | anchor made => exact rules.anchor made
  | tick _ _ ticked holds => exact rules.quiet holds (.of_onTick ticked)
  | block earlier added holds => exact rules.block rfl earlier.reachable holds added
  | attestation _ attested holds => exact rules.quiet holds (.of_onAttestation attested)
  | attesterSlashing _ slashed holds => exact rules.quiet holds (.of_onAttesterSlashing slashed)
  | payloadAttestation _ voted holds =>
    exact rules.quiet holds (.of_onPayloadAttestationMessage voted)
  | envelope _ accepted holds =>
    exact rules.quiet holds (.of_onExecutionPayloadEnvelope accepted)

end Store

end EthLib.Consensus
