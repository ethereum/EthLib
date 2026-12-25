module

public import EthLib.Consensus.Gossip.Block
public import EthLib.Networking.Proofs.Gossip.Validation
public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.ForkChoice.Store

/-!
# Proofs: the outcomes of the block topic

The block topic checks a block in a fixed order, so its outcome is a chain of checks.

From the chain follows which blocks the topic accepts and which it ignores.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset} {statuses : PayloadStatuses}
  {signed : SignedBeaconBlock preset fork} {currentTimeMs : UInt64}

/-! ## Helpers -/

/-- A block state held at the fork of the rule is read across the upgrades as it is. -/
theorem Store.blockStateAcross_of_blockState {root : Root} {state : BeaconState preset fork}
    {slot : Slot} (read : store.blockState fork root = .ok state) :
    store.blockStateAcross config fork checks root slot = .ok state := by
  have held := Store.blockState_ok_iff.mp read
  have forked := Store.forkedBlockState_ok_iff.mpr held
  simp only [Store.blockStateAcross, forked, bind, Except.bind, forkedStateAt_self]

/-- Where a root holds no state of another fork, a read there across the upgrades is plain. -/
theorem Store.blockStateAcross_eq_blockState {root : Root}
    (sameFork : ∀ {forked : ForkedBeaconState preset},
      store.blockStates[root]? = some forked → forked.fork = fork)
    (slot : Slot) :
    store.blockStateAcross config fork checks root slot = store.blockState fork root := by
  unfold Store.blockStateAcross Store.forkedBlockState Store.blockState
  cases held : store.blockStates[root]? with
  | none => rfl
  | some forked =>
    obtain ⟨heldFork, state⟩ := forked
    obtain rfl : heldFork = fork := sameFork held
    simp [forkedStateAt_self, bind, Except.bind, pure, Except.pure]

/-- A head state with a value comes from a head with a value, whose state the store keeps.

A kept state of the fork of the rule is the head state as it is.

A kept state of another fork crosses the upgrades up to the first slot of the fork of the rule. -/
theorem Store.headState_ok {state : BeaconState preset fork}
    (head : store.headState config fork checks = .ok state) :
    ∃ node forked, store.getHead config fork = .ok node ∧
      store.blockStates[node.root]? = some forked ∧
      (forked.get? fork = some state ∨ forked.get? fork = none ∧ ∃ first,
        computeStartSlotAtEpoch preset ((config.activationEpoch fork.consensus).getD 0) =
          .ok first ∧
        forkedStateAt config fork checks node.root forked first = .ok state) := by
  unfold Store.headState at head
  obtain ⟨node, headOk, rest⟩ := bind_ok_iff.mp head
  obtain ⟨forked, forkedOk, read⟩ := bind_ok_iff.mp rest
  refine ⟨node, forked, headOk, Store.forkedBlockState_ok_iff.mp forkedOk, ?_⟩
  cases same : forked.get? fork with
  | some held =>
    simp only [same, pure, Except.pure, Except.ok.injEq] at read
    exact .inl (read ▸ rfl)
  | none =>
    simp only [same] at read
    obtain ⟨first, firstOk, crossed⟩ := bind_ok_iff.mp read
    exact .inr ⟨rfl, first, mapError_ok_iff.mp firstOk, crossed⟩

/-- A parent state of the fork of the block runs its slots up to the slot. -/
theorem parentStateAtSlot_self {root : Root} {state : BeaconState preset fork} {slot : Slot} :
    parentStateAtSlot config fork checks root ⟨fork, state⟩ slot =
      (processSlots config checks state slot).mapError .transition := by
  simp [parentStateAtSlot]

/-- A parent state of an earlier fork is read across the upgrades up to the slot. -/
theorem parentStateAtSlot_of_lt {root : Root} {parentState : ForkedBeaconState preset}
    {slot : Slot} {advanced : BeaconState preset fork} (earlier : parentState.fork < fork)
    (slots : processSlotsAcross config checks parentState slot = .ok ⟨fork, advanced⟩) :
    parentStateAtSlot config fork checks root parentState slot = .ok advanced := by
  have other : parentState.get? fork = none :=
    ForkedBeaconState.get?_eq_none _ fun same => Nat.lt_irrefl _ (same ▸ earlier)
  simp only [parentStateAtSlot, other, forkedStateAt_of_processSlotsAcross other slots]

/-- A parent state of an earlier fork expects the proposer of that state across the upgrades. -/
theorem expectedProposer_of_lt {root : Root} {parentState : ForkedBeaconState preset}
    {slot : Slot} {advanced : BeaconState preset fork} (earlier : parentState.fork < fork)
    (slots : processSlotsAcross config checks parentState slot = .ok ⟨fork, advanced⟩) :
    expectedProposer config fork checks root parentState slot =
      (getBeaconProposerIndex advanced).mapError .accessor := by
  simp only [expectedProposer, parentStateAtSlot_of_lt earlier slots, bind, Except.bind]

/-- Before Bellatrix a parent with no state makes the block rejected. -/
theorem parentWithoutStateOutcome_of_lt_bellatrix {before : fork < .glamsterdam} {slot : Slot}
    {body : BeaconBlockBody preset fork} {status : PayloadValidationStatus}
    (early : ¬ .bellatrix ≤ fork) :
    parentWithoutStateOutcome config checks store before slot body status =
      .ok (.reject "block's parent is invalid") := by
  have notCapella : ¬ .shapella ≤ fork := fun h => early (Nat.le_trans (by decide) h)
  simp [parentWithoutStateOutcome, notCapella, early, pure, Except.pure]

/-- From Capella a parent with no state makes the block rejected or ignored by its payload.

A payload not yet validated rejects, and any other status ignores. -/
theorem parentWithoutStateOutcome_of_capella {before : fork < .glamsterdam} {slot : Slot}
    {body : BeaconBlockBody preset fork} {status : PayloadValidationStatus}
    (capella : .shapella ≤ fork) :
    parentWithoutStateOutcome config checks store before slot body status =
      .ok (if status = PAYLOAD_STATUS_NOT_VALIDATED then
        .reject "block's parent is invalid and its payload is optimistic"
      else .ignore "block's parent is invalid and its payload is processed") := by
  simp [parentWithoutStateOutcome, capella, pure, Except.pure]

/-- Before Bellatrix a block has no payload to check. -/
theorem payloadOutcome_of_lt_bellatrix {state : BeaconState preset fork}
    {before : fork < .glamsterdam} {block : BeaconBlock preset fork}
    {status : PayloadValidationStatus} (early : ¬ .bellatrix ≤ fork) :
    payloadOutcome config state before block status = .ok accept := by
  simp [payloadOutcome, early, pure, Except.pure]

/-- The payload checks reject a block only from Bellatrix, for the time of its payload. -/
theorem payloadOutcome_eq_reject {state : BeaconState preset fork}
    {before : fork < .glamsterdam} {block : BeaconBlock preset fork}
    {status : PayloadValidationStatus} {reason : String}
    (rejected : payloadOutcome config state before block status = .ok (.reject reason)) :
    .bellatrix ≤ fork ∧ reason = "incorrect execution payload timestamp" := by
  unfold payloadOutcome at rejected
  split at rejected
  next bellatrix =>
    refine ⟨bellatrix, ?_⟩
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at rejected
    split at rejected
    · split at rejected
      · simp at rejected
      · rename_i time _
        simp only [Except.ok.injEq] at rejected
        by_cases same : (block.body.executionPayload ⟨bellatrix, before⟩).timestamp == time
        · simp only [same, rejectUnless, ite_true, ValidationResult.accept_andThen] at rejected
          simp [ignoreUnless] at rejected
          split at rejected <;> simp at rejected
        · simp only [same, rejectUnless, Bool.false_eq_true, ite_false] at rejected
          simpa [ValidationResult.andThen] using rejected.symm
    · simp at rejected
  next => simp [pure, Except.pure] at rejected

/-- From Capella the payload checks never reject a payload with the time of its slot. -/
theorem payloadOutcome_ne_reject_of_capella {state : BeaconState preset fork}
    {before : fork < .glamsterdam} {block : BeaconBlock preset fork}
    {status : PayloadValidationStatus} {reason : String} (capella : .shapella ≤ fork)
    (time : computeTimeAtSlot config state.genesisTime block.slot =
      .ok (block.body.executionPayload ⟨Nat.le_trans (by decide) capella, before⟩).timestamp) :
    payloadOutcome config state before block status ≠ .ok (.reject reason) := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) capella
  simp [payloadOutcome, bellatrix, capella, time, bind, Except.bind, Except.mapError, pure,
    Except.pure, rejectUnless, ignoreUnless]

/-- Before Deneb a block commits to no blob, so the limit holds. -/
theorem blobCountWithinLimit_of_lt_deneb {before : fork < .glamsterdam}
    {block : BeaconBlock preset fork} (early : ¬ .dencun ≤ fork) :
    blobCountWithinLimit config before block = true := by
  simp [blobCountWithinLimit, early]

/-! ## Blocks -/

/-- A block whose slot and proposer a valid block had already is ignored. -/
theorem validateBeaconBlock_of_seen (gloas : ¬ .glamsterdam ≤ fork)
    (known : (signed.message.slot, signed.message.proposerIndex) ∈ seen.proposerSlots) :
    validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.ignore "block is not the first valid block for this slot and proposer") := by
  simp [validateBeaconBlock, gloas, known, pure, Except.pure]

/-- A valid block records its slot and proposer, so the same block is then ignored. -/
theorem validateBeaconBlock_recordBeaconBlock (gloas : ¬ .glamsterdam ≤ fork) :
    validateBeaconBlock config checks (seen.recordBeaconBlock signed) store statuses signed
        currentTimeMs =
      .ok (.ignore "block is not the first valid block for this slot and proposer") :=
  validateBeaconBlock_of_seen gloas (by simp [Seen.recordBeaconBlock])

/-- From Gloas the rule is the Gloas chain of checks, which reads no status of payloads. -/
theorem validateBeaconBlock_of_gloas (gloas : .glamsterdam ≤ fork) :
    validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs := by
  simp [validateBeaconBlock, gloas]

section Chain

variable {future : Bool} {finalizedSlot : Slot} {parent : ForkedBeaconBlock preset}
  {parentState state : BeaconState preset fork} {parentForked : ForkedBeaconState preset}
  {node : ForkChoiceNode} {proposer : Validator} {valid : Bool}
  {payload : ValidationResult} {finalizedBlock : Root} {expected : ValidatorIndex}

/-- A block whose parent the node has not seen is ignored, after the first four checks. -/
theorem validateBeaconBlock_of_unknown_parent
    -- The fork is before Gloas.
    (gloas : ¬ .glamsterdam ≤ fork)
    -- The test whether the slot of the block is in the future gives `future`.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds no block at the parent root of the block.
    (unknown : store.blocks[signed.message.parentRoot]? = none) :
    -- The topic gives the outcome of the checks below, in order.
    validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      -- IGNORE unless it is the first valid block of its proposer at its slot.
      .ok ((ignoreUnless (!seen.proposerSlots.contains
          (signed.message.slot, signed.message.proposerIndex))
          "block is not the first valid block for this slot and proposer").andThen fun _ =>
        -- From Fulu, REJECT a block with an attester slashing from the disabled epoch.
        (rejectUnless (attesterSlashingsAllowed config signed.message)
          "block contains attester slashings").andThen fun _ =>
        -- IGNORE when the slot of the block is in the future.
        (ignoreUnless (!future) "block is from a future slot").andThen fun _ =>
        -- IGNORE unless the slot of the block is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          "block is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- Then IGNORE, since the parent block is unknown.
        .ignore "block's parent has not been seen") := by
  unfold validateBeaconBlock
  simp only [gloas, dite_false, clock, start, unknown, bind, Except.bind, pure, Except.pure,
    Except.mapError, ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM,
    rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- The outcome of a block is its chain of checks, in order, once its inputs are computed. -/
theorem validateBeaconBlock_eq
    -- The fork is before Gloas.
    (gloas : ¬ .glamsterdam ≤ fork)
    -- The test whether the slot of the block is in the future gives `future`.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the parent block `parent`.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store keeps the state `parentState` for the parent block.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentForked)
    (headOk : store.getHead config fork = .ok node)
    -- The state after the head of the fork choice is `state`.
    (head : store.blockStateAcross config fork checks node.root signed.message.slot = .ok state)
    -- The proposer index of the block names the validator `proposer` in `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The signature check of the proposer, under `DOMAIN_BEACON_PROPOSER`, gives `valid`.
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    -- The payload checks on `state`, with the status of the parent payload, give `payload`.
    (payloadChecks : payloadOutcome config state (Nat.lt_of_not_le gloas) signed.message
      (statuses.get signed.message.parentRoot) = .ok payload)
    -- The ancestor of the parent at the first slot of the finalized epoch is `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The proposer that `parentState` expects at the slot of the block is `expected`.
    (proposerOf : expectedProposer config fork checks signed.message.parentRoot parentForked
      signed.message.slot = .ok expected) :
    -- The topic gives the outcome of the checks below, in order.
    validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      -- IGNORE unless it is the first valid block of its proposer at its slot.
      .ok ((ignoreUnless (!seen.proposerSlots.contains
          (signed.message.slot, signed.message.proposerIndex))
          "block is not the first valid block for this slot and proposer").andThen fun _ =>
        -- From Fulu, REJECT a block with an attester slashing from the disabled epoch.
        (rejectUnless (attesterSlashingsAllowed config signed.message)
          "block contains attester slashings").andThen fun _ =>
        -- IGNORE when the slot of the block is in the future.
        (ignoreUnless (!future) "block is from a future slot").andThen fun _ =>
        -- IGNORE unless the slot of the block is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          "block is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- From Capella, IGNORE when the payload of the parent is invalid.
        (ignoreUnless (!(decide (.shapella ≤ fork)) ||
          statuses.get signed.message.parentRoot != PAYLOAD_STATUS_INVALIDATED)
          "block's parent is valid and its payload is invalid").andThen fun _ =>
        -- REJECT unless the proposer signed the block.
        (rejectUnless valid "invalid proposer signature").andThen fun _ =>
        -- Then the outcome `payload` of the payload checks.
        payload.andThen fun _ =>
        -- REJECT unless the parent is at an earlier slot than the block.
        (rejectUnless (decide (parent.slot < signed.message.slot))
          "block is not from a higher slot than its parent").andThen fun _ =>
        -- REJECT unless the root of the finalized checkpoint is `finalizedBlock`.
        (rejectUnless (finalizedBlock == store.finalizedCheckpoint.root)
          "finalized checkpoint is not an ancestor of block").andThen fun _ =>
        -- From Deneb, REJECT unless the block commits to at most the most blobs of its epoch.
        (rejectUnless (blobCountWithinLimit config (Nat.lt_of_not_le gloas) signed.message)
          "too many blob kzg commitments").andThen fun _ =>
        -- REJECT unless the proposer of the block is `expected`.
        rejectUnless (signed.message.proposerIndex == expected)
          "block proposer_index does not match expected proposer") := by
  unfold validateBeaconBlock
  simp only [gloas, dite_false, clock, start, known, parentKnown, headOk, head,
    found, signature,
    payloadChecks, checkpoint, proposerOf, bind, Except.bind, pure, Except.pure, Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]
  cases payload <;> simp only [ValidationResult.andThenM, ValidationResult.andThen, pure,
    Except.pure, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- The same holds with the parent and head states held at the fork of the block. -/
theorem validateBeaconBlock_eq_of_same_fork (gloas : ¬ .glamsterdam ≤ fork)
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some ⟨fork, parentState⟩)
    (headOk : store.getHead config fork = .ok node)
    (head : store.blockState fork node.root = .ok state)
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    (payloadChecks : payloadOutcome config state (Nat.lt_of_not_le gloas) signed.message
      (statuses.get signed.message.parentRoot) = .ok payload)
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    (proposerOf : expectedProposer config fork checks signed.message.parentRoot ⟨fork, parentState⟩
      signed.message.slot = .ok expected) :
    validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok ((ignoreUnless (!seen.proposerSlots.contains
          (signed.message.slot, signed.message.proposerIndex))
          "block is not the first valid block for this slot and proposer").andThen fun _ =>
        (rejectUnless (attesterSlashingsAllowed config signed.message)
          "block contains attester slashings").andThen fun _ =>
        (ignoreUnless (!future) "block is from a future slot").andThen fun _ =>
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          "block is not from a slot greater than the latest finalized slot").andThen fun _ =>
        (ignoreUnless (!(decide (.shapella ≤ fork)) ||
          statuses.get signed.message.parentRoot != PAYLOAD_STATUS_INVALIDATED)
          "block's parent is valid and its payload is invalid").andThen fun _ =>
        (rejectUnless valid "invalid proposer signature").andThen fun _ =>
        payload.andThen fun _ =>
        (rejectUnless (decide (parent.slot < signed.message.slot))
          "block is not from a higher slot than its parent").andThen fun _ =>
        (rejectUnless (finalizedBlock == store.finalizedCheckpoint.root)
          "finalized checkpoint is not an ancestor of block").andThen fun _ =>
        (rejectUnless (blobCountWithinLimit config (Nat.lt_of_not_le gloas) signed.message)
          "too many blob kzg commitments").andThen fun _ =>
        rejectUnless (signed.message.proposerIndex == expected)
          "block proposer_index does not match expected proposer") := by
  have headRead := head
  exact validateBeaconBlock_eq gloas clock start known parentKnown headOk
    (Store.blockStateAcross_of_blockState headRead) found signature payloadChecks checkpoint
    proposerOf

/-- Once its inputs are computed, a block with a known parent state is ignored in five cases.

After the first of them, the block must pass the check of its attester slashings. -/
theorem validateBeaconBlock_ignored
    -- The fork is before Gloas.
    (gloas : ¬ .glamsterdam ≤ fork)
    -- The test whether the slot of the block is in the future gives `future`.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the parent block `parent`.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store keeps the state `parentState` for the parent block.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentForked)
    (headOk : store.getHead config fork = .ok node)
    -- The state after the head of the fork choice is `state`.
    (head : store.blockStateAcross config fork checks node.root signed.message.slot = .ok state)
    -- The proposer index of the block names the validator `proposer` in `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The signature check of the proposer, under `DOMAIN_BEACON_PROPOSER`, gives `valid`.
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    -- The payload checks on `state`, with the status of the parent payload, give `payload`.
    (payloadChecks : payloadOutcome config state (Nat.lt_of_not_le gloas) signed.message
      (statuses.get signed.message.parentRoot) = .ok payload)
    -- The ancestor of the parent at the first slot of the finalized epoch is `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The proposer that `parentState` expects at the slot of the block is `expected`.
    (proposerOf : expectedProposer config fork checks signed.message.parentRoot parentForked
      signed.message.slot = .ok expected) :
    -- The topic ignores the block exactly when one of the cases below holds.
    (∃ reason, validateBeaconBlock config checks seen store statuses signed currentTimeMs =
        .ok (.ignore reason)) ↔
      -- A valid block had its slot and its proposer already.
      (signed.message.slot, signed.message.proposerIndex) ∈ seen.proposerSlots ∨
        -- Or its attester slashings are allowed, and one of the later cases holds.
        attesterSlashingsAllowed config signed.message = true ∧
          -- The slot of the block is in the future.
          (future = true ∨
          -- Or the slot of the block is at most `finalizedSlot`.
          signed.message.slot ≤ finalizedSlot ∨
          -- Or, from Capella, the payload of the parent is invalid.
          (.shapella ≤ fork ∧
            statuses.get signed.message.parentRoot = PAYLOAD_STATUS_INVALIDATED) ∨
          -- Or it is signed and the payload checks ignore it, which happens only at Bellatrix.
          (valid = true ∧ ∃ reason, payload = .ignore reason)) := by
  rw [validateBeaconBlock_eq gloas clock start known parentKnown headOk head found signature
    payloadChecks checkpoint proposerOf]
  simp only [Except.ok.injEq, andThen_eq_ignore, ignoreUnless_eq_ignore, rejectUnless_ne_ignore,
    ignoreUnless_eq_accept, rejectUnless_eq_accept]
  cases payload <;> simp [UInt64.not_lt] <;> grind

/-- The same holds with the parent and head states held at the fork of the block. -/
theorem validateBeaconBlock_ignored_of_same_fork (gloas : ¬ .glamsterdam ≤ fork)
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some ⟨fork, parentState⟩)
    (headOk : store.getHead config fork = .ok node)
    (head : store.blockState fork node.root = .ok state)
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    (payloadChecks : payloadOutcome config state (Nat.lt_of_not_le gloas) signed.message
      (statuses.get signed.message.parentRoot) = .ok payload)
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    (proposerOf : expectedProposer config fork checks signed.message.parentRoot ⟨fork, parentState⟩
      signed.message.slot = .ok expected) :
    (∃ reason, validateBeaconBlock config checks seen store statuses signed currentTimeMs =
        .ok (.ignore reason)) ↔
      (signed.message.slot, signed.message.proposerIndex) ∈ seen.proposerSlots ∨
        attesterSlashingsAllowed config signed.message = true ∧
          (future = true ∨ signed.message.slot ≤ finalizedSlot ∨
          (.shapella ≤ fork ∧
            statuses.get signed.message.parentRoot = PAYLOAD_STATUS_INVALIDATED) ∨
          (valid = true ∧ ∃ reason, payload = .ignore reason)) := by
  have headRead := head
  exact validateBeaconBlock_ignored gloas clock start known parentKnown headOk
    (Store.blockStateAcross_of_blockState headRead) found signature payloadChecks checkpoint
    proposerOf

/-- A block with a known parent state is valid exactly when every check passes. -/
theorem validateBeaconBlock_eq_accept
    -- The fork is before Gloas.
    (gloas : ¬ .glamsterdam ≤ fork)
    -- The test whether the slot of the block is in the future gives `future`.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the parent block `parent`.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store keeps the state `parentState` for the parent block.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentForked)
    (headOk : store.getHead config fork = .ok node)
    -- The state after the head of the fork choice is `state`.
    (head : store.blockStateAcross config fork checks node.root signed.message.slot = .ok state)
    -- The proposer index of the block names the validator `proposer` in `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The signature check of the proposer, under `DOMAIN_BEACON_PROPOSER`, gives `valid`.
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    -- The payload checks on `state`, with the status of the parent payload, give `payload`.
    (payloadChecks : payloadOutcome config state (Nat.lt_of_not_le gloas) signed.message
      (statuses.get signed.message.parentRoot) = .ok payload)
    -- The ancestor of the parent at the first slot of the finalized epoch is `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The proposer that `parentState` expects at the slot of the block is `expected`.
    (proposerOf : expectedProposer config fork checks signed.message.parentRoot parentForked
      signed.message.slot = .ok expected) :
    -- The topic accepts the block exactly when every check below passes.
    validateBeaconBlock config checks seen store statuses signed currentTimeMs = .ok accept ↔
      -- No valid block had its slot and its proposer.
      (signed.message.slot, signed.message.proposerIndex) ∉ seen.proposerSlots ∧
        -- From Fulu, no attester slashing in a block of the disabled epoch or later.
        attesterSlashingsAllowed config signed.message = true ∧
        -- The slot of the block is not in the future.
        future = false ∧
        -- The slot of the block is after `finalizedSlot`.
        finalizedSlot < signed.message.slot ∧
        -- From Capella, the payload of the parent is not invalid.
        (¬ .shapella ≤ fork ∨
          statuses.get signed.message.parentRoot ≠ PAYLOAD_STATUS_INVALIDATED) ∧
        -- The proposer signed the block.
        valid = true ∧
        -- The payload checks accept it.
        payload = accept ∧
        -- The parent is at an earlier slot than the block.
        parent.slot < signed.message.slot ∧
        -- The root of the finalized checkpoint is `finalizedBlock`.
        finalizedBlock = store.finalizedCheckpoint.root ∧
        -- From Deneb, the block commits to at most the most blobs of its epoch.
        blobCountWithinLimit config (Nat.lt_of_not_le gloas) signed.message = true ∧
        -- The proposer of the block is `expected`.
        signed.message.proposerIndex = expected := by
  rw [validateBeaconBlock_eq gloas clock start known parentKnown headOk head found signature
    payloadChecks checkpoint proposerOf]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  grind

/-- The same holds with the parent and head states held at the fork of the block. -/
theorem validateBeaconBlock_eq_accept_of_same_fork (gloas : ¬ .glamsterdam ≤ fork)
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some ⟨fork, parentState⟩)
    (headOk : store.getHead config fork = .ok node)
    (head : store.blockState fork node.root = .ok state)
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    (payloadChecks : payloadOutcome config state (Nat.lt_of_not_le gloas) signed.message
      (statuses.get signed.message.parentRoot) = .ok payload)
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    (proposerOf : expectedProposer config fork checks signed.message.parentRoot ⟨fork, parentState⟩
      signed.message.slot = .ok expected) :
    validateBeaconBlock config checks seen store statuses signed currentTimeMs = .ok accept ↔
      (signed.message.slot, signed.message.proposerIndex) ∉ seen.proposerSlots ∧
        attesterSlashingsAllowed config signed.message = true ∧
        future = false ∧ finalizedSlot < signed.message.slot ∧
        (¬ .shapella ≤ fork ∨
          statuses.get signed.message.parentRoot ≠ PAYLOAD_STATUS_INVALIDATED) ∧
        valid = true ∧ payload = accept ∧ parent.slot < signed.message.slot ∧
        finalizedBlock = store.finalizedCheckpoint.root ∧
        blobCountWithinLimit config (Nat.lt_of_not_le gloas) signed.message = true ∧
        signed.message.proposerIndex = expected := by
  have headRead := head
  exact validateBeaconBlock_eq_accept gloas clock start known parentKnown headOk
    (Store.blockStateAcross_of_blockState headRead) found signature payloadChecks checkpoint
    proposerOf

end Chain

/-! ## Blocks from Gloas

From Gloas the topic runs its own chain of checks, with the same results.
-/

section Gloas

variable {gloas : .glamsterdam ≤ fork} {future valid : Bool} {finalizedSlot : Slot}
  {parent : ForkedBeaconBlock preset} {parentState state advanced : BeaconState preset fork}
  {parentForked : ForkedBeaconState preset} {node : ForkChoiceNode}
  {proposer : Validator} {finalizedBlock : Root} {expected : ValidatorIndex}
  {bid : ExecutionPayloadBid preset fork}

/-- From Gloas a block whose slot and proposer a valid block had already is ignored. -/
theorem validateGloasBeaconBlock_of_seen
    (known : (signed.message.slot, signed.message.proposerIndex) ∈ seen.proposerSlots) :
    validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs =
      .ok (.ignore "block is not the first valid block for this slot and proposer") := by
  simp [validateGloasBeaconBlock, known, pure, Except.pure]

/-- From Gloas a valid block records its slot and proposer, so the same block is then ignored. -/
theorem validateGloasBeaconBlock_recordBeaconBlock :
    validateGloasBeaconBlock config checks (seen.recordBeaconBlock signed) store gloas signed
        currentTimeMs =
      .ok (.ignore "block is not the first valid block for this slot and proposer") :=
  validateGloasBeaconBlock_of_seen (by simp [Seen.recordBeaconBlock])

/-- From Gloas the outcome of a block is its chain of checks, once its inputs are computed. -/
theorem validateGloasBeaconBlock_eq
    -- The test whether the slot of the block is in the future gives `future`.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the parent block `parent`.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store keeps the state `parentState` for the parent block.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentForked)
    (headOk : store.getHead config fork = .ok node)
    -- The state after the head of the fork choice is `state`.
    (head : store.blockStateAcross config fork checks node.root signed.message.slot = .ok state)
    -- The proposer index of the block names the validator `proposer` in `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The signature check of the proposer, under `DOMAIN_BEACON_PROPOSER`, gives `valid`.
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    -- The ancestor of the parent at the first slot of the finalized epoch is `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- Processing the slots up to the slot of the block takes `parentState` to `advanced`.
    (slots : parentStateAtSlot config fork checks signed.message.parentRoot parentForked
      signed.message.slot = .ok advanced)
    -- The proposer of the slot of the block in `advanced` is `expected`.
    (proposerOf : getBeaconProposerIndex advanced = .ok expected)
    -- The block carries the bid `bid`.
    (bidOf : (signed.message.body.signedExecutionPayloadBid gloas).message = bid) :
    -- The topic gives the outcome of the checks below, in order.
    validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs =
      -- IGNORE unless it is the first valid block of its proposer at its slot.
      .ok ((ignoreUnless (!seen.proposerSlots.contains
          (signed.message.slot, signed.message.proposerIndex))
          "block is not the first valid block for this slot and proposer").andThen fun _ =>
        -- REJECT a block with an attester slashing from the disabled epoch.
        (rejectUnless (attesterSlashingsAllowed config signed.message)
          "block contains attester slashings").andThen fun _ =>
        -- IGNORE when the slot of the block is in the future.
        (ignoreUnless (!future) "block is from a future slot").andThen fun _ =>
        -- IGNORE unless the slot of the block is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          "block is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- REJECT unless the proposer signed the block.
        (rejectUnless valid "invalid proposer signature").andThen fun _ =>
        -- IGNORE when the parent is full and the store holds no verified payload of it.
        (ignoreUnless (!(Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent == .full) ||
            store.isPayloadVerified signed.message.parentRoot)
          "parent payload is not verified").andThen fun _ =>
        -- REJECT unless the parent is at an earlier slot than the block.
        (rejectUnless (decide (parent.slot < signed.message.slot))
          "block is not from a higher slot than its parent").andThen fun _ =>
        -- REJECT unless the root of the finalized checkpoint is `finalizedBlock`.
        (rejectUnless (finalizedBlock == store.finalizedCheckpoint.root)
          "finalized checkpoint is not an ancestor of block").andThen fun _ =>
        -- REJECT unless the bid commits to at most the most blobs per block at the block's epoch.
        (rejectUnless (decide (bid.blobKzgCommitments.data.size ≤ (config.getBlobParameters
              (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat))
          "too many blob kzg commitments").andThen fun _ =>
        -- REJECT unless the parent block of the bid is the parent of the block.
        (rejectUnless (bid.parentBlockRoot == signed.message.parentRoot)
          "bid's parent does not equal block's parent").andThen fun _ =>
        -- REJECT unless the proposer of the block is `expected`.
        (rejectUnless (signed.message.proposerIndex == expected)
          "block proposer_index does not match expected proposer").andThen fun _ =>
        -- If the parent is not full, REJECT unless the bid builds on the latest block hash.
        rejectUnless (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent == .full ||
            bid.parentBlockHash == advanced.latestBlockHash gloas)
          "bid does not build on the parent's execution head") := by
  unfold validateGloasBeaconBlock
  simp only [clock, start, known, parentKnown, headOk, head, found, signature, checkpoint, slots,
    proposerOf, bidOf, bind, Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThenM,
    ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- The same holds with the parent and head states held at the fork of the block. -/
theorem validateGloasBeaconBlock_eq_of_same_fork
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some ⟨fork, parentState⟩)
    (headOk : store.getHead config fork = .ok node)
    (head : store.blockState fork node.root = .ok state)
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    (slots : processSlots config checks parentState signed.message.slot = .ok advanced)
    (proposerOf : getBeaconProposerIndex advanced = .ok expected)
    (bidOf : (signed.message.body.signedExecutionPayloadBid gloas).message = bid) :
    validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs =
      .ok ((ignoreUnless (!seen.proposerSlots.contains
          (signed.message.slot, signed.message.proposerIndex))
          "block is not the first valid block for this slot and proposer").andThen fun _ =>
        (rejectUnless (attesterSlashingsAllowed config signed.message)
          "block contains attester slashings").andThen fun _ =>
        (ignoreUnless (!future) "block is from a future slot").andThen fun _ =>
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          "block is not from a slot greater than the latest finalized slot").andThen fun _ =>
        (rejectUnless valid "invalid proposer signature").andThen fun _ =>
        (ignoreUnless (!(Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent == .full) ||
            store.isPayloadVerified signed.message.parentRoot)
          "parent payload is not verified").andThen fun _ =>
        (rejectUnless (decide (parent.slot < signed.message.slot))
          "block is not from a higher slot than its parent").andThen fun _ =>
        (rejectUnless (finalizedBlock == store.finalizedCheckpoint.root)
          "finalized checkpoint is not an ancestor of block").andThen fun _ =>
        (rejectUnless (decide (bid.blobKzgCommitments.data.size ≤ (config.getBlobParameters
              (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat))
          "too many blob kzg commitments").andThen fun _ =>
        (rejectUnless (bid.parentBlockRoot == signed.message.parentRoot)
          "bid's parent does not equal block's parent").andThen fun _ =>
        (rejectUnless (signed.message.proposerIndex == expected)
          "block proposer_index does not match expected proposer").andThen fun _ =>
        rejectUnless (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent == .full ||
            bid.parentBlockHash == advanced.latestBlockHash gloas)
          "bid does not build on the parent's execution head") := by
  have headRead := head
  exact validateGloasBeaconBlock_eq clock start known parentKnown headOk
    (Store.blockStateAcross_of_blockState headRead) found signature checkpoint
    (by rw [parentStateAtSlot_self, slots]; rfl) proposerOf bidOf

/-- From Gloas a block is valid exactly when every check passes, once its inputs are computed. -/
theorem validateGloasBeaconBlock_eq_accept
    -- The test whether the slot of the block is in the future gives `future`.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the parent block `parent`.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store keeps the state `parentState` for the parent block.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentForked)
    (headOk : store.getHead config fork = .ok node)
    -- The state after the head of the fork choice is `state`.
    (head : store.blockStateAcross config fork checks node.root signed.message.slot = .ok state)
    -- The proposer index of the block names the validator `proposer` in `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The signature check of the proposer, under `DOMAIN_BEACON_PROPOSER`, gives `valid`.
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    -- The ancestor of the parent at the first slot of the finalized epoch is `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- Processing the slots up to the slot of the block takes `parentState` to `advanced`.
    (slots : parentStateAtSlot config fork checks signed.message.parentRoot parentForked
      signed.message.slot = .ok advanced)
    -- The proposer of the slot of the block in `advanced` is `expected`.
    (proposerOf : getBeaconProposerIndex advanced = .ok expected)
    -- The block carries the bid `bid`.
    (bidOf : (signed.message.body.signedExecutionPayloadBid gloas).message = bid) :
    -- The topic accepts the block exactly when every check below passes.
    validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs = .ok accept ↔
      -- No valid block had its slot and its proposer.
      (signed.message.slot, signed.message.proposerIndex) ∉ seen.proposerSlots ∧
        -- A block of `ATTESTER_SLASHINGS_DISABLED_EPOCH` or later has no attester slashing.
        attesterSlashingsAllowed config signed.message = true ∧
        -- The slot of the block is not in the future.
        future = false ∧
        -- The slot of the block is after `finalizedSlot`.
        finalizedSlot < signed.message.slot ∧
        -- The proposer signed the block.
        valid = true ∧
        -- If the parent is full, the store holds a verified payload of it.
        (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent = .full →
          store.isPayloadVerified signed.message.parentRoot = true) ∧
        -- The parent is at an earlier slot than the block.
        parent.slot < signed.message.slot ∧
        -- The root of the finalized checkpoint is `finalizedBlock`.
        finalizedBlock = store.finalizedCheckpoint.root ∧
        -- The bid commits to at most the most blobs per block at the epoch of the block.
        bid.blobKzgCommitments.data.size ≤
          (config.getBlobParameters
            (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat ∧
        -- The parent block of the bid is the parent of the block.
        bid.parentBlockRoot = signed.message.parentRoot ∧
        -- The proposer of the block is `expected`.
        signed.message.proposerIndex = expected ∧
        -- If the parent is not full, the bid builds on the latest block hash of `advanced`.
        (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent ≠ .full →
          bid.parentBlockHash = advanced.latestBlockHash gloas) := by
  rw [validateGloasBeaconBlock_eq clock start known parentKnown headOk head found signature
    checkpoint slots proposerOf bidOf]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  simp
  grind

/-- The same holds with the parent and head states held at the fork of the block. -/
theorem validateGloasBeaconBlock_eq_accept_of_same_fork
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some ⟨fork, parentState⟩)
    (headOk : store.getHead config fork = .ok node)
    (head : store.blockState fork node.root = .ok state)
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    (signature : isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey proposer.xmssPubkey signed.signature
      signed.xmssSignature = .ok valid)
    (checkpoint : store.getCheckpointBlock fork signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    (slots : processSlots config checks parentState signed.message.slot = .ok advanced)
    (proposerOf : getBeaconProposerIndex advanced = .ok expected)
    (bidOf : (signed.message.body.signedExecutionPayloadBid gloas).message = bid) :
    validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs = .ok accept ↔
      (signed.message.slot, signed.message.proposerIndex) ∉ seen.proposerSlots ∧
        attesterSlashingsAllowed config signed.message = true ∧
        future = false ∧ finalizedSlot < signed.message.slot ∧ valid = true ∧
        (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent = .full →
          store.isPayloadVerified signed.message.parentRoot = true) ∧
        parent.slot < signed.message.slot ∧ finalizedBlock = store.finalizedCheckpoint.root ∧
        bid.blobKzgCommitments.data.size ≤
          (config.getBlobParameters
            (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat ∧
        bid.parentBlockRoot = signed.message.parentRoot ∧
        signed.message.proposerIndex = expected ∧
        (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent ≠ .full →
          bid.parentBlockHash = advanced.latestBlockHash gloas) := by
  have headRead := head
  exact validateGloasBeaconBlock_eq_accept clock start known parentKnown headOk
    (Store.blockStateAcross_of_blockState headRead) found signature checkpoint
    (by rw [parentStateAtSlot_self, slots]; rfl) proposerOf bidOf

/-- From Gloas a valid block on the full parent has the payload of its parent verified.

The store then holds that payload. -/
theorem isPayloadVerified_of_validateGloasBeaconBlock
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    (full : Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent = .full)
    (accepted : validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    store.isPayloadVerified signed.message.parentRoot = true := by
  cases verified : store.isPayloadVerified signed.message.parentRoot
  · unfold validateGloasBeaconBlock at accepted
    -- A block whose attester slashings are not allowed is not accepted either.
    cases allowed : attesterSlashingsAllowed config signed.message
    · simp only [allowed, ignoreUnless_andThenM, rejectUnless_andThenM, Bool.false_eq_true,
        ↓reduceIte] at accepted
      split at accepted <;> simp [pure, Except.pure] at accepted
    simp only [known, full, verified, allowed, beq_self_eq_true, Bool.not_true, Bool.false_or,
      ignoreUnless_andThenM, rejectUnless_andThenM, bind, Except.bind, ↓reduceIte] at accepted
    revert accepted
    repeat' (first | split | intro)
    all_goals simp_all [pure, Except.pure, Except.mapError]
  · rfl

end Gloas

end EthLib.Consensus
