module

public import EthLib.Consensus.BeaconApi.ValidatorData
public import EthLib.Consensus.Proofs.HonestAggregateSignatures
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.BeaconApi.Responses
import EthLib.Consensus.Proofs.BeaconApi.Encoding
import EthLib.Consensus.Proofs.BeaconApi.ObjectEvents
import EthLib.Consensus.Proofs.Containers.Attestation
import EthLib.Consensus.Proofs.Containers.Builder
import EthLib.Consensus.Proofs.Containers.SyncCommittee
import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.ForkChoice.Head

/-!
# Proofs: the data that the Beacon API hands a validator

What the attestation data, payload attestation data, aggregate and contribution answers hold.

When each answer and its response refuse, and with which code.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Fork} {config : Config}

/-! ## Errors -/

/-- After the check of a node, an answer refuses with a code in two cases only.

It refuses an optimistic node with code 503.

For a verified node, it refuses with a code exactly when the rest of the answer does. -/
theorem checkNodeVerified_bind_error_iff {α : Type} {optimistic : OptimisticStore preset fork}
    {node : ForkChoiceNode} {rest : Unit → Except ErrorMessage α} {code : Nat} :
    (∃ error, (checkNodeVerified config optimistic node >>= rest) = .error error ∧
        error.code = code) ↔
      isNodeExecutionOptimistic config optimistic node = true ∧ code = 503 ∨
        isNodeExecutionOptimistic config optimistic node = false ∧
          ∃ error, rest () = .error error ∧ error.code = code := by
  unfold checkNodeVerified
  cases isNodeExecutionOptimistic config optimistic node <;>
    simp [optimisticBlockError, bind, Except.bind, eq_comm]

/-- A node of a known block before Gloas whose root is optimistic is refused with code 503.

This holds at every fork of the store.

The fork of the block is that of the epoch of its slot. -/
theorem checkNodeVerified_of_blockFork_lt {optimistic : OptimisticStore preset fork}
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (known : optimistic.blocks[node.root]? = some block)
    (early : blockFork config block < .glamsterdam)
    (rooted : optimistic.isOptimistic node.root = true) :
    ∃ error, checkNodeVerified config optimistic node = .error error ∧ error.code = 503 := by
  refine ⟨optimisticBlockError node.root, ?_, rfl⟩
  rw [checkNodeVerified, isNodeExecutionOptimistic_of_blockFork_lt known early, rooted]
  rfl

/-- The check of a block reads whether the block is optimistic. -/
theorem checkBlockVerified_eq {optimistic : OptimisticStore preset fork} {root : Root} :
    checkBlockVerified config optimistic root =
      if isExecutionOptimistic config optimistic root then .error (optimisticBlockError root)
      else .ok () :=
  rfl

/-- After the check of a block, an answer refuses with a code in two cases only.

It refuses an optimistic block with code 503.

For a verified block, it refuses with a code exactly when the rest of the answer does. -/
theorem checkBlockVerified_bind_error_iff {α : Type} {optimistic : OptimisticStore preset fork}
    {root : Root} {rest : Unit → Except ErrorMessage α} {code : Nat} :
    (∃ error, (checkBlockVerified config optimistic root >>= rest) = .error error ∧
        error.code = code) ↔
      isExecutionOptimistic config optimistic root = true ∧ code = 503 ∨
        isExecutionOptimistic config optimistic root = false ∧
          ∃ error, rest () = .error error ∧ error.code = code :=
  checkNodeVerified_bind_error_iff

/-- From Gloas, data with an index of 1 reads the full node of its block. -/
theorem attestationNode_of_gloas_of_index {data : AttestationData} (gloas : .glamsterdam ≤ fork)
    (one : data.index = 1) :
    attestationNode fork data = { root := data.beaconBlockRoot, payloadStatus := .full } := by
  simp [attestationNode, gloas, one]

/-- Before Gloas, the data of an attestation reads the pending node of its block. -/
theorem attestationNode_of_lt_gloas {data : AttestationData} (before : fork < .glamsterdam) :
    attestationNode fork data = { root := data.beaconBlockRoot } := by
  have notGloas : ¬ .glamsterdam ≤ fork := fun after => Nat.not_le_of_lt before after
  simp [attestationNode, notGloas]

/-- A failed construction refuses with a code other than 500 only for an index out of range.

That refusal has code 400.

It needs a code other than 500, the code of an internal error. -/
private theorem mapError_constructionError_iff {β : Type} {built : Except ValidatorDutyError β}
    {code : Nat} (notInternal : code ≠ 500) :
    (∃ error, built.mapError constructionError = .error error ∧ error.code = code) ↔
      code = 400 ∧ ∃ index limit, built = .error (.indexOutOfRange index limit) := by
  constructor
  · rintro ⟨error, failed, rfl⟩
    obtain ⟨fault, rfl, rfl⟩ := mapError_eq_error_iff.mp failed
    cases fault <;> simp_all [constructionError, internalError]
  · rintro ⟨rfl, index, limit, rfl⟩
    exact ⟨_, rfl, rfl⟩

/-- A failed construction refuses with code 500 for every fault but an index out of range. -/
private theorem mapError_constructionError_internal_iff {β : Type}
    {built : Except ValidatorDutyError β} :
    (∃ error, built.mapError constructionError = .error error ∧ error.code = 500) ↔
      ∃ fault, built = .error fault ∧ ∀ index limit, fault ≠ .indexOutOfRange index limit := by
  constructor
  · rintro ⟨error, failed, code⟩
    obtain ⟨fault, rfl, rfl⟩ := mapError_eq_error_iff.mp failed
    refine ⟨fault, rfl, fun index limit same => ?_⟩
    subst same
    simp [constructionError] at code
  · rintro ⟨fault, rfl, inRange⟩
    refine ⟨_, rfl, ?_⟩
    cases fault
    case indexOutOfRange index limit => exact absurd rfl (inRange index limit)
    all_goals simp [constructionError, internalError]

/-! ## Attestation data -/

/-- The state taken to a slot is at that slot. -/
theorem stateAtSlot_slot {config : Config} {state after : BeaconState preset fork} {slot : Slot}
    (computed : stateAtSlot config state slot = .ok after) : after.slot = slot := by
  unfold stateAtSlot at computed
  split_ifs at computed with below same
  · simp [Except.ok.injEq] at computed; subst computed; exact same.symm
  · obtain ⟨_, advanced⟩ := processSlots_slot (mapError_ok_iff.mp computed)
    exact advanced

/-- Taking a state to a slot gets code 500 exactly when the empty slots up to that slot fail.

For that refusal, the slot must be after the slot of the state. -/
theorem stateAtSlot_internal_iff {config : Config} {state : BeaconState preset fork}
    {slot : Slot} :
    (∃ error, stateAtSlot config state slot = .error error ∧ error.code = 500) ↔
      state.slot < slot ∧ ∃ fault, processSlots config .bls state slot = .error fault := by
  unfold stateAtSlot
  by_cases below : slot < state.slot
  · simp [below, slotBeforeHead, UInt64.not_lt.mpr (UInt64.le_of_lt below)]
  by_cases same : slot = state.slot
  · simp [same]
  have after : state.slot < slot :=
    UInt64.lt_of_le_of_ne (UInt64.not_lt.mp below) (Ne.symm same)
  simp only [below, same, after, ite_false, true_and]
  cases processSlots config .bls state slot <;> simp [Except.mapError, internalError]

/-- A produced attestation data comes from the head state taken to the slot. -/
private theorem produceAttestationData_spec
    -- The configuration, the store, the optimistic store, the request and the data.
    {config : Config} {store : Store preset}
    {optimistic : OptimisticStore preset fork} {slot : Slot} {committeeIndex : CommitteeIndex}
    {data : AttestationData}
    -- The answer produces the data `data`.
    (produced : produceAttestationData config store optimistic slot committeeIndex = .ok data) :
    -- There are a head node, some slot and a state.
    ∃ (head : ForkChoiceNode) (blockSlot : Slot) (state : BeaconState preset fork),
      -- The head of the store is `head`.
      store.getHead config fork = .ok head ∧
      -- The head node is verified, not optimistic.
      isNodeExecutionOptimistic config optimistic head = false ∧
      -- The data is that of `state` for the head, at `blockSlot`, the committee and the payload.
      getAttestationData state head.root blockSlot committeeIndex head.payloadStatus =
        -- The state is at the requested slot.
        .ok data ∧ state.slot = slot := by
  unfold produceAttestationData at produced
  simp only [bind_ok_iff] at produced
  obtain ⟨head, got, produced⟩ := produced
  cases hb : store.blocks[head.root]? with
  | none => simp [hb] at produced
  | some block =>
    cases hs : store.blockStates[head.root]? with
    | none => simp [hb, hs] at produced
    | some headState =>
      simp only [hb, hs, bind_ok_iff, checkNodeVerified] at produced
      obtain ⟨_, checked, current, _, produced⟩ := produced
      by_cases late : current < slot
      · simp [late, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at produced
      simp only [late, ite_false] at produced
      have verified : isNodeExecutionOptimistic config optimistic head = false := by
        cases h : isNodeExecutionOptimistic config optimistic head <;> simp [h] at checked ⊢
      -- The state at the slot sits at the slot, whether or not it crossed an upgrade.
      split at produced
      · obtain ⟨state, atSlot, built⟩ := bind_ok_iff.mp produced
        exact ⟨head, block.slot, state, mapError_ok_iff.mp got, verified,
          mapError_ok_iff.mp built, stateAtSlot_slot atSlot⟩
      · rename_i other
        split at produced
        · simp [bind, Except.bind] at produced
        · obtain ⟨state, atSlot, built⟩ := bind_ok_iff.mp produced
          exact ⟨head, block.slot, state, mapError_ok_iff.mp got, verified,
            mapError_ok_iff.mp built, forkedStateAt_slot other (mapError_ok_iff.mp atSlot)⟩

/-- The attestation data names the head of the store, at the requested slot.

The payload of the head block is verified. -/
theorem produceAttestationData_head {config : Config} {store : Store preset}
    {optimistic : OptimisticStore preset fork} {slot : Slot} {committeeIndex : CommitteeIndex}
    {data : AttestationData}
    (produced : produceAttestationData config store optimistic slot committeeIndex = .ok data) :
    ∃ head, store.getHead config fork = .ok head ∧ data.beaconBlockRoot = head.root ∧
      isNodeExecutionOptimistic config optimistic head = false ∧ data.slot = slot := by
  obtain ⟨head, blockSlot, state, got, verified, made, same⟩ := produceAttestationData_spec produced
  obtain ⟨-, -, slotOf, rootOf, -⟩ := getAttestationData_eq_ok_iff.mp made
  exact ⟨head, got, rootOf, verified, by rw [slotOf, same]⟩

/-- At Electra or Fulu, the index of the attestation data is 0.

A slot of a later fork is answered under the rule of the fork of the optimistic store. -/
theorem produceAttestationData_index {config : Config} {store : Store preset}
    {optimistic : OptimisticStore preset fork} {slot : Slot} {committeeIndex : CommitteeIndex}
    {data : AttestationData} (electra : .pectra ≤ fork) (beforeGloas : fork < .glamsterdam)
    (produced : produceAttestationData config store optimistic slot committeeIndex = .ok data) :
    data.index = 0 := by
  obtain ⟨_, _, _, _, _, made, _⟩ := produceAttestationData_spec produced
  obtain ⟨indexed, _⟩ := getAttestationData_eq_ok_iff.mp made
  rw [attestationDataIndex_of_pectra_of_lt_glamsterdam electra beforeGloas] at indexed
  exact (Except.ok.inj indexed).symm

/-- The payload attestation data names the block of its slot on the chain of the head.

It holds the slot and the two flags given. -/
theorem producePayloadAttestationData_block {config : Config} {store : Store preset}
    {slot : Slot} {payloadPresent blobDataAvailable : Bool} {data : PayloadAttestationData}
    (produced :
      producePayloadAttestationData config fork store slot payloadPresent blobDataAvailable =
        .ok (some data)) :
    ∃ head, headRoot config fork store = some head ∧
      blockAtSlot fork store head slot = some data.beaconBlockRoot ∧ data.slot = slot ∧
      data.payloadPresent = payloadPresent ∧ data.blobDataAvailable = blobDataAvailable := by
  unfold producePayloadAttestationData at produced
  by_cases gloas : .glamsterdam ≤ fork
  swap
  · simp [gloas, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at produced
  cases hr : headRoot config fork store with
  | none => simp [gloas, hr] at produced
  | some head =>
    cases hb : blockAtSlot fork store head slot with
    | none => simp [gloas, hr, hb, pure, Except.pure] at produced
    | some root =>
      simp [gloas, hr, hb, pure, Except.pure] at produced
      subst produced
      exact ⟨head, rfl, hb, rfl, rfl, rfl⟩

/-- Computing the index in attestation data never fails.

From Gloas, the payload status must not be pending. -/
private theorem attestationDataIndex_ok_exists {slot headSlot : Slot}
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus}
    (settled : .glamsterdam ≤ fork → payloadStatus ≠ .pending) :
    ∃ index, attestationDataIndex fork slot headSlot committeeIndex payloadStatus = .ok index := by
  unfold attestationDataIndex
  split_ifs with gloas <;> cases payloadStatus <;> simp_all

/-- Building attestation data never fails for an index out of range. -/
private theorem getAttestationData_ne_indexOutOfRange {state : BeaconState preset fork}
    {headRoot : Root} {headSlot : Slot} {committeeIndex : CommitteeIndex}
    {payloadStatus : PayloadStatus} {index limit : UInt64} :
    getAttestationData state headRoot headSlot committeeIndex payloadStatus ≠
      .error (.indexOutOfRange index limit) := by
  intro failed
  unfold getAttestationData at failed
  rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
  · unfold attestationDataIndex at failed
    split_ifs at failed
    cases payloadStatus <;> simp at failed
  rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
  · unfold getEpochBoundaryBlockRoot at failed
    rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
    · obtain ⟨_, -, mapped⟩ := mapError_eq_error_iff.mp failed
      cases mapped
    split at failed
    · simp [pure, Except.pure] at failed
    · obtain ⟨_, -, mapped⟩ := mapError_eq_error_iff.mp failed
      cases mapped
  · simp [pure, Except.pure] at failed

/-- Building attestation data gets code 500 exactly when the root of its target fails.

From Gloas, the payload status must not be pending. -/
private theorem getAttestationData_internal_iff {state : BeaconState preset fork}
    {headRoot : Root} {headSlot : Slot} {committeeIndex : CommitteeIndex}
    {payloadStatus : PayloadStatus} (settled : .glamsterdam ≤ fork → payloadStatus ≠ .pending) :
    (∃ error, (getAttestationData state headRoot headSlot committeeIndex payloadStatus).mapError
      constructionError = .error error ∧ error.code = 500) ↔
      ∃ fault, getEpochBoundaryBlockRoot state headRoot = .error fault := by
  have anyFault : (∃ fault, getAttestationData state headRoot headSlot committeeIndex
      payloadStatus = .error fault ∧ ∀ index limit, fault ≠ .indexOutOfRange index limit) ↔
      ∃ fault, getAttestationData state headRoot headSlot committeeIndex payloadStatus =
        .error fault :=
    ⟨fun ⟨fault, failed, _⟩ => ⟨fault, failed⟩, fun ⟨fault, failed⟩ => ⟨fault, failed,
      fun _ _ same => getAttestationData_ne_indexOutOfRange (same ▸ failed)⟩⟩
  rw [mapError_constructionError_internal_iff, anyFault]
  obtain ⟨index, indexed⟩ := attestationDataIndex_ok_exists (slot := state.slot)
    (headSlot := headSlot) (committeeIndex := committeeIndex) settled
  unfold getAttestationData
  rw [indexed]
  cases getEpochBoundaryBlockRoot state headRoot <;> simp [bind, Except.bind, pure, Except.pure]

/-- Once the checks before a step pass, the answer gets code 500 exactly when that step fails. -/
theorem produceAttestationData_internal_iff {config : Config} {store : Store preset}
    {optimistic : OptimisticStore preset fork} {slot : Slot} {committeeIndex : CommitteeIndex} :
    -- The answer, the attestation data at the head of the store, is an error with code 500.
    (∃ error, produceAttestationData config store optimistic slot committeeIndex =
      .error error ∧ error.code = 500) ↔
      -- The first step, which finds the head of the store, fails.
      (∃ fault, store.getHead config fork = .error fault) ∨
      -- Or that step finds the head `head`.
      ∃ head, store.getHead config fork = .ok head ∧
        -- The store holds no block for the root of the head.
        (store.blocks[head.root]? = none ∨
          -- Or the store holds no state after the block of the head.
          store.blockStates[head.root]? = none ∨
          -- Or the store holds the block `block` of the head.
          ∃ block forked, store.blocks[head.root]? = some block ∧
            -- The store holds the state `forked` after the block of the head.
            store.blockStates[head.root]? = some forked ∧
            -- The head node is not optimistic, so the check with code 503 passes.
            isNodeExecutionOptimistic config optimistic head = false ∧
            -- The next step, which reads the current slot of the store, fails.
            ((∃ fault, store.getCurrentSlot config = .error fault) ∨
              -- Or that step reads the current slot `current`.
              ∃ current, store.getCurrentSlot config = .ok current ∧
                -- The requested slot is at most the current slot.
                slot ≤ current ∧
                -- A head state of the given fork goes through the empty slots up to the slot.
                ((∃ headState, forked = ⟨fork, headState⟩ ∧
                  -- The requested slot is after the slot of the head state.
                  ((headState.slot < slot ∧
                      -- The step of the empty slots up to the requested slot fails.
                      ∃ fault, processSlots config .bls headState slot = .error fault) ∨
                    -- Or the head state, taken to a requested slot not before its own, is `state`.
                    ∃ state, stateAtSlot config headState slot = .ok state ∧
                      -- The last step, which takes the root of the target from `state`, fails.
                      ∃ fault, getEpochBoundaryBlockRoot state head.root = .error fault)) ∨
                  -- A head state of another fork is read at the given fork.
                  (forked.fork ≠ fork ∧
                    -- The requested slot is not before the slot of the head state.
                    forked.state.slot ≤ slot ∧
                    -- Reading the head state at the given fork and slot fails.
                    ((∃ fault, forkedStateAt config fork .bls head.root forked slot =
                        .error fault) ∨
                      -- Or that read gives `state`.
                      ∃ state, forkedStateAt config fork .bls head.root forked slot = .ok state ∧
                        -- The last step, which takes the root of the target from `state`, fails.
                        ∃ fault, getEpochBoundaryBlockRoot state head.root = .error fault))))) := by
  unfold produceAttestationData
  cases got : store.getHead config fork with
  | error fault => simp [Except.mapError, internalError, bind, Except.bind]
  | ok head =>
    simp only [Except.mapError, bind, Except.bind, reduceCtorEq, exists_false, false_or,
      Except.ok.injEq, exists_eq_left']
    cases store.blocks[head.root]? with
    | none => simp [internalError]
    | some block =>
      -- Or the store holds no state after the block of the head.
      cases stored : store.blockStates[head.root]? with
      | none => simp [internalError]
      | some forked =>
        simp only [reduceCtorEq, false_or, Option.some.injEq, exists_and_left, exists_eq_left']
        unfold checkNodeVerified
        cases isNodeExecutionOptimistic config optimistic head with
        | true => simp [optimisticBlockError]
        | false =>
          simp only [Bool.false_eq_true, ite_false, true_and]
          cases store.getCurrentSlot config with
          | error fault => simp [internalError]
          -- The requested slot is at most the current slot.
          | ok current =>
            simp only [reduceCtorEq, exists_false, false_or, Except.ok.injEq, exists_eq_left']
            by_cases late : current < slot
            · simp [late, UInt64.not_le.mpr late, throw, throwThe, MonadExceptOf.throw]
            have notLate : slot ≤ current := UInt64.not_lt.mp late
            simp only [late, ite_false, notLate, true_and]
            -- The head state is of the given fork or of another one.
            by_cases sameFork : forked.fork = fork
            · obtain ⟨stateFork, headState⟩ := forked
              dsimp only at sameFork
              subst sameFork
              simp only [ForkedBeaconState.get?_self, ne_eq, not_true_eq_false, false_and,
                or_false, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and, exists_eq_left']
              cases atSlot : stateAtSlot config headState slot with
              | error fault =>
                have internal := stateAtSlot_internal_iff (config := config)
                  (state := headState) (slot := slot)
                rw [atSlot] at internal
                simp only [reduceCtorEq, false_and, exists_false, or_false, Except.error.injEq,
                  exists_eq_left'] at internal ⊢
                exact internal
              | ok state =>
                have notInternal : ¬ (headState.slot < slot ∧
                    ∃ fault, processSlots config .bls headState slot = .error fault) := by
                  intro failed
                  obtain ⟨_, refused, -⟩ := stateAtSlot_internal_iff.mpr failed
                  rw [atSlot] at refused
                  cases refused
                simp only [notInternal, Except.ok.injEq, exists_eq_left', false_or]
                -- Computing the index of the data never fails.
                -- That holds since from Gloas the head is never a pending node.
                simpa only [Except.mapError] using
                  getAttestationData_internal_iff fun gloas => Store.getHead_ne_pending gloas got
            · have other := ForkedBeaconState.get?_eq_none forked sameFork
              have notSame : ∀ headState : BeaconState preset fork,
                  forked ≠ ⟨fork, headState⟩ := by
                rintro _ rfl
                exact sameFork rfl
              simp only [other, notSame, sameFork, false_and, exists_false, false_or, ne_eq,
                not_false_eq_true, true_and]
              by_cases below : slot < forked.state.slot
              · simp [below, UInt64.not_le.mpr below, slotBeforeHead]
              simp only [below, ite_false, UInt64.not_lt.mp below, true_and]
              cases forkedStateAt config fork .bls head.root forked slot with
              | error fault => simp [internalError]
              | ok state =>
                simp only [reduceCtorEq, exists_false, false_or, Except.ok.injEq,
                  exists_eq_left']
                simpa only [Except.mapError] using
                  getAttestationData_internal_iff fun gloas => Store.getHead_ne_pending gloas got

/-- The payload attestation data answer gets code 500 exactly when the store has no head.

For that refusal, the fork must be from Gloas. -/
theorem producePayloadAttestationData_internal_iff {config : Config}
    {store : Store preset} {slot : Slot} {payloadPresent blobDataAvailable : Bool} :
    (∃ error,
      producePayloadAttestationData config fork store slot payloadPresent blobDataAvailable =
        .error error ∧ error.code = 500) ↔
      .glamsterdam ≤ fork ∧ ∃ fault, store.getHead config fork = .error fault := by
  unfold producePayloadAttestationData headRoot
  by_cases gloas : .glamsterdam ≤ fork
  swap
  · simp [gloas, beforeForkError, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  cases store.getHead config fork with
  | error fault => simp [gloas, internalError, Except.toOption]
  | ok head => simp [gloas, Except.toOption, pure, Except.pure]

/-! ## Aggregates -/

/-- Before Electra, a built aggregate comes from the first matching attestation. -/
private theorem aggregateAttestation_lt
    -- The state, the optimistic store, the collected attestations, the request and the aggregate.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {aggregate : Attestation preset fork}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate) :
    -- Some attestation `first` is the first that matches the request.
    ∃ first, attestations.find? (matchesRequest · dataRoot slot committeeIndex) = some first ∧
      -- The block that its data votes for is verified, not optimistic.
      isExecutionOptimistic config optimistic first.data.beaconBlockRoot = false ∧
      -- The aggregate is the join of the attestations with the data of that match.
      constructAggregate config state before first.data attestations = .ok aggregate := by
  unfold aggregateAttestation at built
  simp only [before, ↓reduceDIte] at built
  cases found : attestations.find? (matchesRequest · dataRoot slot committeeIndex) with
  | none => simp [found] at built
  | some first =>
    rw [found] at built
    simp only [bind_ok_iff, checkBlockVerified_eq] at built
    obtain ⟨_, checked, built⟩ := built
    refine ⟨first, rfl, ?_, mapError_ok_iff.mp built⟩
    cases h : isExecutionOptimistic config optimistic first.data.beaconBlockRoot <;>
      simp [h] at checked ⊢

/-- From Electra, a built aggregate comes from the first matching single attestation. -/
private theorem aggregateAttestation_ge
    -- The state, the optimistic store, the collected attestations, the request and the aggregate.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {aggregate : Attestation preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate) :
    -- Some single attestation `first` is the first that matches the request.
    ∃ first, singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) = some first ∧
      -- The node that its data votes for is verified, not optimistic.
      isNodeExecutionOptimistic config optimistic (attestationNode fork first.data) = false ∧
      -- The aggregate joins the single attestations of the committee with the data of that match.
      constructAggregateOfSingleAttestations config state first.data committeeIndex singles =
        .ok aggregate := by
  unfold aggregateAttestation at built
  have notBefore : ¬ fork < .pectra := fun h => Nat.not_le_of_lt h electra
  simp only [notBefore, ↓reduceDIte] at built
  cases found : singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) with
  | none => simp [found] at built
  | some first =>
    rw [found] at built
    simp only [bind_ok_iff, checkNodeVerified] at built
    obtain ⟨_, checked, built⟩ := built
    refine ⟨first, rfl, ?_, mapError_ok_iff.mp built⟩
    cases h : isNodeExecutionOptimistic config optimistic (attestationNode fork first.data) <;>
      simp [h] at checked ⊢

/-- An aggregate has the requested data root and slot, and the node it votes for is verified. -/
theorem aggregateAttestation_matching
    -- The state, the optimistic store, the collected attestations, the request and the aggregate.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {aggregate : Attestation preset fork}
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate) :
    -- The data of the aggregate has the requested root.
    hasRoot aggregate.data dataRoot = true ∧ aggregate.data.slot = slot ∧
      -- The node that the data votes for is verified, not optimistic.
      isNodeExecutionOptimistic config optimistic (attestationNode fork aggregate.data) =
        false := by
  by_cases before : fork < .pectra
  · obtain ⟨first, found, verified, made⟩ := aggregateAttestation_lt before built
    have matched := List.find?_some found
    obtain ⟨_, _, _, _, _, sameData, _⟩ := constructAggregate_spec made
    simp only [matchesRequest, Bool.and_eq_true, beq_iff_eq] at matched
    rw [sameData, attestationNode_of_lt_gloas (Nat.lt_trans before (by decide))]
    exact ⟨matched.1.1, matched.1.2, verified⟩
  · obtain ⟨first, found, verified, made⟩ :=
      aggregateAttestation_ge (Nat.not_lt.mp before) built
    have matched := List.find?_some found
    obtain ⟨_, _, _, _, _, sameData, _, _⟩ :=
      constructAggregateOfSingleAttestations_spec made
    simp only [singleMatchesRequest, Bool.and_eq_true, beq_iff_eq] at matched
    rw [sameData]
    exact ⟨matched.1.1, matched.1.2, verified⟩

/-- Before Electra, an aggregate is the honest aggregate of the attestations with its data. -/
theorem aggregateAttestation_construct_of_lt_electra
    -- The state, the optimistic store, the collected attestations, the request and the aggregate.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {aggregate : Attestation preset fork}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate) :
    -- The data of the aggregate has the requested committee index.
    aggregate.data.index = committeeIndex ∧
      -- The aggregate is the join of the attestations with its data.
      constructAggregate config state before aggregate.data attestations = .ok aggregate := by
  obtain ⟨first, found, _, made⟩ := aggregateAttestation_lt before built
  have matched := List.find?_some found
  obtain ⟨_, _, _, _, _, sameData, _⟩ := constructAggregate_spec made
  simp only [matchesRequest, Bool.and_eq_true, beq_iff_eq] at matched
  rw [sameData]
  exact ⟨matched.2, made⟩

/-- From Electra, an aggregate is the honest aggregate of the single attestations with its data. -/
theorem aggregateAttestation_construct_of_electra
    -- The state, the optimistic store, the collected attestations, the request and the aggregate.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {aggregate : Attestation preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate) :
    -- The aggregate joins the single attestations of the requested committee with its data.
    constructAggregateOfSingleAttestations config state aggregate.data committeeIndex singles =
      .ok aggregate := by
  obtain ⟨first, _, _, made⟩ := aggregateAttestation_ge electra built
  obtain ⟨_, _, _, _, _, sameData, _, _⟩ := constructAggregateOfSingleAttestations_spec made
  rw [sameData]
  exact made

/-- Before Electra, an aggregate sets a bit exactly when an attestation with its data sets it. -/
theorem aggregateAttestation_bits_of_lt_electra
    -- The state, the optimistic store, the collected attestations, the request and the aggregate.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {aggregate : Attestation preset fork}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate) :
    -- The requested committee at the slot of the data is some `committee`.
    ∃ committee, getBeaconCommittee config state aggregate.data.slot committeeIndex =
      .ok committee ∧
      -- Each attestation with the data of the aggregate has one bit for each member.
      (∀ attestation ∈ attestations, attestation.data = aggregate.data →
        attestation.aggregationBits.bits.size = committee.size) ∧
      -- The aggregate has one bit for each member.
      aggregate.aggregationBits.bits.size = committee.size ∧
      -- For each seat, the aggregate sets its bit exactly when such an attestation sets it.
      ∀ seat < committee.size, aggregate.aggregationBits.bits.getD seat false = true ↔
        ∃ attestation ∈ attestations, attestation.data = aggregate.data ∧
          attestation.aggregationBits.bits.getD seat false = true := by
  obtain ⟨sameIndex, made⟩ := aggregateAttestation_construct_of_lt_electra before built
  obtain ⟨committee, got, _, sizes, bits, _, _⟩ := constructAggregate_spec made
  rw [sameIndex] at got
  refine ⟨committee, got,
    fun a ha h => sizes a (List.mem_filter.2 ⟨ha, by simpa using h⟩),
    by simp [bits], fun seat below => ?_⟩
  simp [bits, below, Array.getD_eq_getD_getElem?]

/-- From Electra, the attesters of an aggregate are those of the matching single attestations. -/
theorem aggregateAttestation_attesters_of_electra
    -- The state, the optimistic store, the collected attestations, the request and the aggregate.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {aggregate : Attestation preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate) :
    -- The attesting indices of the aggregate are some `indices`.
    ∃ indices, getAttestingIndices config state aggregate = .ok indices ∧
      -- A validator is among them exactly when a matching single attestation names it.
      ∀ validatorIndex, validatorIndex ∈ indices ↔
        -- It matches when it has the data of the aggregate and the requested committee.
        ∃ single ∈ singles, single.data = aggregate.data ∧
          single.committeeIndex = committeeIndex ∧ single.attesterIndex = validatorIndex := by
  exact mem_getAttestingIndices_constructAggregateOfSingleAttestations electra
    (aggregateAttestation_construct_of_electra electra built)

/-- From Electra, the committee bits of an aggregate mark the requested committee alone. -/
theorem aggregateAttestation_committeeBits_of_electra
    -- The state, the optimistic store, the collected attestations, the request and the aggregate.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {aggregate : Attestation preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate) :
    -- The committee bits set the bit of the requested committee and no other.
    getCommitteeIndices (aggregate.committeeBits electra) = [committeeIndex] :=
  getCommitteeIndices_constructAggregateOfSingleAttestations electra
    (aggregateAttestation_construct_of_electra electra built)

/-- Before Electra, an aggregate of distinct honest attesters passes its indexed check. -/
theorem aggregateAttestation_valid_of_lt_electra
    -- The configuration, the state, the optimistic store, the attestations and the request.
    {config : Config}
    {state : BeaconState preset fork} {optimistic : OptimisticStore preset fork}
    {attestations : List (Attestation preset fork)} {singles : List (SingleAttestation fork)}
    {dataRoot : Root} {slot : Slot} {committeeIndex : CommitteeIndex}
    -- The aggregate, the signers and the secret key of each validator.
    {aggregate : Attestation preset fork} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate)
    -- The attestations with its data are, in order, those the signers build honestly with it.
    (honest : List.Forall₂ (fun index attestation =>
      constructAttestation config state before aggregate.data index (key index) = .ok attestation)
        signers (attestations.filter (·.data = aggregate.data)))
    -- The signers are distinct.
    (distinct : signers.Nodup)
    -- The registry holds each signer, with the public key of its secret key.
    (registered : ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    -- The secret keys of the signers do not sum to zero.
    (sum : ((signers.map key).map (·.val)).sum ≠ 0) :
    -- The aggregate has an indexed attestation `indexed`.
    ∃ indexed, getIndexedAttestation config state aggregate
        (.absent (Nat.lt_trans before (by decide))) = .ok indexed ∧
      -- That indexed attestation passes its check, with the BLS signature checks.
      isValidIndexedAttestation config .bls state indexed = .ok true := by
  exact isValidIndexedAttestation_constructAggregate honest distinct registered sum
    (aggregateAttestation_construct_of_lt_electra before built).2

/-- From Electra, an aggregate of distinct honest single attesters passes its indexed check. -/
theorem aggregateAttestation_valid_of_electra
    -- The configuration, the state, the optimistic store, the attestations and the request.
    {config : Config}
    {state : BeaconState preset fork} {optimistic : OptimisticStore preset fork}
    {attestations : List (Attestation preset fork)} {singles : List (SingleAttestation fork)}
    {dataRoot : Root} {slot : Slot} {committeeIndex : CommitteeIndex}
    -- The aggregate, the signers and the secret key of each validator.
    {aggregate : Attestation preset fork} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator : XMSSProver}
    {checks : XMSSChecks} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {leafIndex : ValidatorIndex → Since .pq fork UInt64}
    {proof : Since .pq fork (AttestationProof preset)}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The answer builds the aggregate `aggregate`.
    (built : aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .ok aggregate)
    -- The singles of its data and committee are, in order, those the signers build honestly.
    (honest : List.Forall₂ (fun index single =>
      constructSingleAttestation config state prover aggregate.data committeeIndex index
        (fun _ => key index) (xmssKey index) (leafIndex index) = .ok single)
        signers (committeeSingles aggregate.data committeeIndex singles))
    -- The signers are distinct.
    (distinct : fork < .pq → signers.Nodup)
    -- The registry holds each signer, with the public key of its secret key.
    (registered : fork < .pq → ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    -- The secret keys of the signers do not sum to zero.
    (sum : fork < .pq → ((signers.map key).map (·.val)).sum ≠ 0)
    (keyPairs : ∀ pq : .pq ≤ fork, ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧
        ∀ root,
          checks.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (leafIndex index pq) root) = true)
    (proves : .pq ≤ fork → aggregator.ProveCompleteOn checks)
    (proved : ∀ pq : .pq ≤ fork, ∃ signatures,
      getAggregateXmssSignatures config state pq aggregate.data committeeIndex singles =
        .ok signatures ∧
        getAggregateStark config state pq aggregator aggregate signatures = .ok (proof pq)) :
    -- The aggregate has an indexed attestation `indexed`.
    (∀ _ : fork < .pq, ∃ indexed, getIndexedAttestation config state aggregate proof =
        -- That indexed attestation passes its check, with the BLS signature checks.
        .ok indexed ∧ isValidIndexedAttestation config .bls state indexed = .ok true) ∧
      ∀ pq : .pq ≤ fork, ∃ statements,
        getAttestationStatements config state pq aggregate = .ok statements ∧
          checks.verifyAggregates statements ⟨(proof pq).data⟩ = true :=
  isValidIndexedAttestation_constructAggregateOfSingleAttestations electra honest distinct
    registered sum keyPairs proves (aggregateAttestation_construct_of_electra electra built)
    proved

/-- Before Electra, the construction of an aggregate never fails for an index out of range. -/
private theorem constructAggregate_ne_indexOutOfRange {state : BeaconState preset fork}
    {before : fork < .pectra} {data : AttestationData}
    {attestations : List (Attestation preset fork)} {index limit : UInt64} :
    constructAggregate config state before data attestations ≠ .error
      (.indexOutOfRange index limit) := by
  intro failed
  unfold constructAggregate at failed
  split at failed
  · simp [throw, throwThe, MonadExceptOf.throw] at failed
  rcases bind_eq_error failed with failed | ⟨committee, -, failed⟩
  · obtain ⟨_, -, mapped⟩ := mapError_eq_error_iff.mp failed
    cases mapped
  split at failed
  · simp [throw, throwThe, MonadExceptOf.throw] at failed
  dsimp only at failed
  rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
  · obtain ⟨_, -, mapped⟩ := mapError_eq_error_iff.mp failed
    cases mapped
  · rename_i signature
    cases signature <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at failed

/-- An aggregate of single attestations fails for an index out of range in one case only.

That case is a committee index not below the most committees a slot can have. -/
private theorem constructAggregateOfSingleAttestations_indexOutOfRange_iff
    {state : BeaconState preset fork} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {singles : List (SingleAttestation fork)} :
    (∃ index limit,
      constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .error (.indexOutOfRange index limit)) ↔
      maxCommitteesPerSlot preset fork ≤ committeeIndex := by
  unfold constructAggregateOfSingleAttestations
  by_cases inside : committeeIndex < maxCommitteesPerSlot preset fork
  swap
  · simp [inside, throw, throwThe, MonadExceptOf.throw]
    exact UInt64.not_lt.mp inside
  simp only [inside, dite_true]
  refine ⟨fun ⟨index, limit, failed⟩ => ?_,
    fun outside => absurd inside (UInt64.not_lt.mpr outside)⟩
  split at failed
  · simp [throw, throwThe, MonadExceptOf.throw] at failed
  rcases bind_eq_error failed with failed | ⟨committee, -, failed⟩
  · obtain ⟨_, -, mapped⟩ := mapError_eq_error_iff.mp failed
    cases mapped
  split at failed
  · simp [throw, throwThe, MonadExceptOf.throw] at failed
  split at failed
  · split at failed
    · simp [pure, Except.pure] at failed
    rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
    · obtain ⟨_, -, mapped⟩ := mapError_eq_error_iff.mp failed
      cases mapped
    · rename_i signature
      cases signature <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at failed
  · simp [throw, throwThe, MonadExceptOf.throw] at failed

/-- Before Electra, the aggregate answer refuses with a code other than 500 in two cases only. -/
theorem aggregateAttestation_error_iff_of_lt_electra {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {code : Nat}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The code is not 500, the code of an internal error.
    (notInternal : code ≠ 500) :
    -- The aggregate answer is an error with the code `code`.
    (∃ error, aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .error error ∧ error.code = code) ↔
      -- Code 404 when no attestation matches the data root, slot and committee.
      code = 404 ∧ (¬∃ attestation ∈ attestations, hasRoot attestation.data dataRoot = true ∧
        attestation.data.slot = slot ∧ attestation.data.index = committeeIndex) ∨
      -- Or code 503 when the block of the first match is optimistic.
      ∃ first, attestations.find? (matchesRequest · dataRoot slot committeeIndex) = some first ∧
        isExecutionOptimistic config optimistic first.data.beaconBlockRoot = true ∧ code = 503 := by
  unfold aggregateAttestation
  simp only [before, ↓reduceDIte]
  have unmatched : (¬∃ attestation ∈ attestations, hasRoot attestation.data dataRoot = true ∧
      attestation.data.slot = slot ∧ attestation.data.index = committeeIndex) ↔
      attestations.find? (matchesRequest · dataRoot slot committeeIndex) = none := by
    simp [List.find?_eq_none, matchesRequest]
  rw [unmatched]
  cases attestations.find? (matchesRequest · dataRoot slot committeeIndex) with
  | none => simp [noMatchError, @eq_comm _ 404 code]
  | some first =>
    simp only [checkBlockVerified_bind_error_iff, mapError_constructionError_iff notInternal,
      constructAggregate_ne_indexOutOfRange]
    simp

/-- From Electra, the aggregate answer refuses with a code other than 500 in three cases only. -/
theorem aggregateAttestation_error_iff_of_electra {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {code : Nat}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The code is not 500, the code of an internal error.
    (notInternal : code ≠ 500) :
    -- The aggregate answer is an error with the code `code`.
    (∃ error, aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .error error ∧ error.code = code) ↔
      -- Code 404 when no single attestation matches the data root, slot and committee.
      code = 404 ∧ (¬∃ single ∈ singles, hasRoot single.data dataRoot = true ∧
        single.data.slot = slot ∧ single.committeeIndex = committeeIndex) ∨
      -- Or some single attestation matches, and `first` is the first match.
      ∃ first, singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) = some first ∧
        -- Code 503 when the node that the first match votes for is optimistic.
        (isNodeExecutionOptimistic config optimistic (attestationNode fork first.data) = true ∧
            code = 503 ∨
          -- Or that node is verified.
          isNodeExecutionOptimistic config optimistic (attestationNode fork first.data) = false ∧
            -- The code is 400, for a committee index out of range.
            code = 400 ∧
            maxCommitteesPerSlot preset fork ≤ committeeIndex) := by
  unfold aggregateAttestation
  have notBefore : ¬ fork < .pectra := fun h => Nat.not_le_of_lt h electra
  simp only [notBefore, ↓reduceDIte]
  have unmatched : (¬∃ single ∈ singles, hasRoot single.data dataRoot = true ∧
      single.data.slot = slot ∧ single.committeeIndex = committeeIndex) ↔
      singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) = none := by
    simp [List.find?_eq_none, singleMatchesRequest]
  rw [unmatched]
  cases singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) with
  | none => simp [noMatchError, @eq_comm _ 404 code]
  | some first =>
    simp only [checkNodeVerified_bind_error_iff, mapError_constructionError_iff notInternal,
      constructAggregateOfSingleAttestations_indexOutOfRange_iff]
    simp

/-- Before Electra, the aggregate answer gets code 500 exactly when its construction fails. -/
theorem aggregateAttestation_internal_iff_of_lt_electra
    -- The state, the optimistic store, the collected attestations and the request.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex}
    -- The fork is before Electra.
    (before : fork < .pectra) :
    -- The answer refuses with code 500, the code of an internal error.
    (∃ error, aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .error error ∧ error.code = 500) ↔
      -- Some attestation `first` is the first that matches the request.
      ∃ first, attestations.find? (matchesRequest · dataRoot slot committeeIndex) = some first ∧
        -- The block that its data votes for is verified, not optimistic.
        isExecutionOptimistic config optimistic first.data.beaconBlockRoot = false ∧
        -- The join of the attestations with the data of that match fails.
        ∃ fault, constructAggregate config state before first.data attestations = .error fault := by
  unfold aggregateAttestation
  simp only [before, ↓reduceDIte]
  cases attestations.find? (matchesRequest · dataRoot slot committeeIndex) with
  | none => simp [noMatchError]
  | some first =>
    have anyFault : (∃ fault, constructAggregate config state before first.data attestations =
        .error fault ∧ ∀ index limit, fault ≠ .indexOutOfRange index limit) ↔
        ∃ fault, constructAggregate config state before first.data attestations = .error fault :=
      ⟨fun ⟨fault, failed, _⟩ => ⟨fault, failed⟩, fun ⟨fault, failed⟩ => ⟨fault, failed,
        fun _ _ same => constructAggregate_ne_indexOutOfRange (same ▸ failed)⟩⟩
    simp only [checkBlockVerified_bind_error_iff, mapError_constructionError_internal_iff, anyFault]
    simp

/-- From Electra, the aggregate answer refuses with code 500 exactly when its construction fails. -/
theorem aggregateAttestation_internal_iff_of_electra {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) :
    -- The answer refuses with code 500, the code of an internal error.
    (∃ error, aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .error error ∧ error.code = 500) ↔
      -- Some single attestation `first` is the first that matches the request.
      ∃ first, singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) = some first ∧
        -- The node that its data votes for is verified, not optimistic.
        isNodeExecutionOptimistic config optimistic (attestationNode fork first.data) = false ∧
        committeeIndex < maxCommitteesPerSlot preset fork ∧
        ∃ fault,
          -- The join of the single attestations of the committee with the data of that match fails.
          constructAggregateOfSingleAttestations config state first.data committeeIndex singles =
            .error fault := by
  unfold aggregateAttestation
  have notBefore : ¬ fork < .pectra := fun h => Nat.not_le_of_lt h electra
  simp only [notBefore, ↓reduceDIte]
  cases singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) with
  | none => simp [noMatchError]
  | some first =>
    have outside := constructAggregateOfSingleAttestations_indexOutOfRange_iff (config := config)
      (state := state)
      (data := first.data) (committeeIndex := committeeIndex) (singles := singles)
    have inRangeFault : (∃ fault, constructAggregateOfSingleAttestations config state first.data
        committeeIndex singles = .error fault ∧
          ∀ index limit, fault ≠ .indexOutOfRange index limit) ↔
        committeeIndex < maxCommitteesPerSlot preset fork ∧
          ∃ fault, constructAggregateOfSingleAttestations config state first.data committeeIndex
            singles = .error fault := by
      constructor
      · rintro ⟨fault, failed, inRange⟩
        refine ⟨UInt64.not_le.mp fun above => ?_, fault, failed⟩
        obtain ⟨index, limit, failedIndex⟩ := outside.mpr above
        exact inRange index limit (Except.error.inj (failed.symm.trans failedIndex))
      · rintro ⟨inside, fault, failed⟩
        exact ⟨fault, failed, fun index limit same => UInt64.not_le.mpr inside
          (outside.mp ⟨index, limit, same ▸ failed⟩)⟩
    simp only [checkNodeVerified_bind_error_iff, mapError_constructionError_internal_iff,
      inRangeFault]
    simp

/-- The first match is among the attestations with its data, which the construction joins. -/
theorem mem_filter_data_of_find?_matchesRequest
    {attestations : List (Attestation preset fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {first : Attestation preset fork}
    (found : attestations.find? (matchesRequest · dataRoot slot committeeIndex) = some first) :
    first ∈ attestations.filter (·.data = first.data) :=
  List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, by simp⟩

/-- The first match is among the single attestations of the committee with its data.

The construction from Electra joins exactly those. -/
theorem mem_committeeSingles_of_find?_singleMatchesRequest
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex} {first : SingleAttestation fork}
    (found : singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) = some first) :
    first ∈ committeeSingles first.data committeeIndex singles := by
  have matched := List.find?_some found
  simp only [singleMatchesRequest, Bool.and_eq_true, beq_iff_eq] at matched
  exact List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, by simp [matched.2]⟩

/-- Before Electra, the aggregate answer gets code 500 exactly when one of four faults occurs. -/
theorem aggregateAttestation_internal_iff_faults_of_lt_electra {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex}
    -- The fork is before Electra.
    (before : fork < .pectra) :
    -- The answer refuses with code 500, the code of an internal error.
    (∃ error, aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .error error ∧ error.code = 500) ↔
      -- Some attestation `first` is the first that matches the request.
      ∃ first, attestations.find? (matchesRequest · dataRoot slot committeeIndex) = some first ∧
        -- The block that its data votes for is verified, not optimistic.
        isExecutionOptimistic config optimistic first.data.beaconBlockRoot = false ∧
        -- The committee of the requested slot and index has no value.
        ((∃ error, getBeaconCommittee config state slot committeeIndex = .error error) ∨
          -- Or that committee is `committee`, and one of the three faults below occurs.
          ∃ committee, getBeaconCommittee config state slot committeeIndex = .ok committee ∧
            -- An attestation with the data of the first match has bits of another size.
            ((∃ attestation ∈ attestations.filter (·.data = first.data),
                attestation.aggregationBits.bits.size ≠ committee.size) ∨
              -- The signature of such an attestation does not decode.
              (∃ attestation ∈ attestations.filter (·.data = first.data),
                ∃ error, G2.uncompress (attestation.signature (Nat.lt_trans before (by decide))) =
                  .error error) ∨
              -- Their signatures aggregate to the point at infinity.
              Signatures.aggregate ((attestations.filter (·.data = first.data)).map
                (·.signature (Nat.lt_trans before (by decide)))).toArray =
                  .ok Signatures.G2_POINT_AT_INFINITY)) := by
  rw [aggregateAttestation_internal_iff_of_lt_electra before]
  refine exists_congr fun first => and_congr_right fun found => and_congr_right fun _ => ?_
  -- The first match has the requested slot and index.
  have matched := List.find?_some found
  simp only [matchesRequest, Bool.and_eq_true, beq_iff_eq] at matched
  simp only [exists_constructAggregate_eq_error_iff, matched.1.2, matched.2,
    getAggregateSignature, blsAggregateSignatures_eq_error_iff,
    blsAggregateSignatures_eq_ok_none_iff]
  rw [Signatures.exists_aggregate_map_eq_error_iff
      (mem_filter_data_of_find?_matchesRequest found)]

/-- From Electra, code 500 of the aggregate answer comes exactly when one of five faults occurs. -/
theorem aggregateAttestation_internal_iff_faults_of_electra {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) :
    -- The answer refuses with code 500, the code of an internal error.
    (∃ error, aggregateAttestation config state optimistic attestations singles dataRoot slot
      committeeIndex = .error error ∧ error.code = 500) ↔
      -- Some single attestation `first` is the first that matches the request.
      ∃ first, singles.find? (singleMatchesRequest · dataRoot slot committeeIndex) = some first ∧
        -- The node that its data votes for is verified, not optimistic.
        isNodeExecutionOptimistic config optimistic (attestationNode fork first.data) = false ∧
        committeeIndex < maxCommitteesPerSlot preset fork ∧
        -- The committee of the requested slot and index has no value.
        ((∃ error, getBeaconCommittee config state slot committeeIndex = .error error) ∨
          -- Or that committee is `committee`, and one of the four faults below occurs.
          ∃ committee, getBeaconCommittee config state slot committeeIndex = .ok committee ∧
            -- A single attestation of the committee with that data has an attester outside it.
            ((∃ single ∈ committeeSingles first.data committeeIndex singles,
                single.attesterIndex ∉ committee) ∨
              -- The committee has more members than the limit of an attestation.
              maxAttesters preset fork < committee.size ∨
              -- The signature of such a single attestation does not decode.
              (∃ before : fork < .pq, ∃ single ∈ committeeSingles first.data committeeIndex singles,
                ∃ error, G2.uncompress (single.signature before) = .error error) ∨
              -- Their signatures aggregate to the point at infinity.
              ∃ before : fork < .pq,
                Signatures.aggregate ((committeeSingles first.data committeeIndex singles).map
                  (·.signature before)).toArray = .ok Signatures.G2_POINT_AT_INFINITY)) := by
  rw [aggregateAttestation_internal_iff_of_electra electra]
  refine exists_congr fun first => and_congr_right fun found => and_congr_right fun _ =>
    and_congr_right fun inside => ?_
  -- The first match has the requested slot.
  have matched := List.find?_some found
  simp only [singleMatchesRequest, Bool.and_eq_true, beq_iff_eq] at matched
  rw [exists_constructAggregateOfSingleAttestations_eq_error_iff, matched.1.2]
  simp only [Signatures.exists_aggregate_map_eq_error_iff
      (mem_committeeSingles_of_find?_singleMatchesRequest found)]
  -- An index in range is not a fault, and the first match is a single attestation to join.
  have nonempty := List.ne_nil_of_mem (mem_committeeSingles_of_find?_singleMatchesRequest found)
  simp only [UInt64.not_le.mpr inside, nonempty, false_or]

/-! ## Sync committee contributions -/

/-- From Altair, a contribution sets the bit of a seat exactly when its member sent a message. -/
theorem produceSyncCommitteeContribution_bits
    -- The state, the optimistic store, the messages and the request are any.
    {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {optimistic : OptimisticStore preset fork}
    {messages : List SyncCommitteeMessage} {slot : Slot} {subcommitteeIndex : UInt64}
    {root : Root} {contribution : SyncCommitteeContribution preset}
    -- The answer produces the contribution `contribution`.
    (produced : produceSyncCommitteeContribution config state altair optimistic messages slot
      subcommitteeIndex root = .ok contribution) :
    -- The sync committee that signs in the slot is some `committee`.
    ∃ committee, syncCommitteeAtSlot state altair slot = some committee ∧
      -- The subcommittee index names a subnet.
      ∃ inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT,
        -- The block of the root is verified, not optimistic.
        isExecutionOptimistic config optimistic root = false ∧
        -- The contribution has the requested slot.
        contribution.slot = slot ∧
        -- It has the requested root.
        contribution.beaconBlockRoot = root ∧
        -- It has the requested subcommittee.
        contribution.subcommitteeIndex = subcommitteeIndex ∧
        -- For each seat of the subcommittee, its bit is set exactly when a message counts for it.
        ∀ seat : Fin (syncSubcommitteeSize preset),
          contribution.aggregationBits.bits[seat.val] = true ↔
          -- Such a message has the requested slot and root.
          ∃ message ∈ messages, message.slot = slot ∧ message.beaconBlockRoot = root ∧
            -- Its validator is known, with the key at that seat of the subcommittee.
            ∃ validator, getValidator state message.validatorIndex = .ok validator ∧
              validator.pubkey = syncSubcommitteeKey committee subcommitteeIndex inRange seat := by
  unfold produceSyncCommitteeContribution at produced
  by_cases same : slot = state.slot
  swap
  · simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at produced
  subst same
  by_cases inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT
  swap
  · simp [inRange, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at produced
  simp only [inRange, ite_true, bind_ok_iff, checkBlockVerified_eq] at produced
  obtain ⟨_, checked, produced⟩ := produced
  cases got : syncCommitteeAtSlot state altair state.slot with
  | none => simp [got, throw, throwThe, MonadExceptOf.throw] at produced
  | some committee =>
  simp only [got] at produced
  have built := produced
  refine ⟨committee, rfl, inRange, ?_⟩
  cases built' : constructSyncCommitteeContribution state committee root subcommitteeIndex
    (messages.filter (inSubcommittee state (syncSubcommitteePubkeys committee
      subcommitteeIndex.toNat))) with
  | error fault => cases fault <;> simp [built', throw, throwThe, MonadExceptOf.throw] at built
  | ok c =>
    simp [built', pure, Except.pure] at built
    subst built
    obtain ⟨_, h1, h2, h3, h4⟩ := constructSyncCommitteeContribution_spec built'
    refine ⟨?_, h1, h2, h3, fun seat => (h4 seat).trans ⟨fun ⟨m, hm, rest⟩ => ?_, ?_⟩⟩
    · cases h : isExecutionOptimistic config optimistic root <;> simp [h] at checked ⊢
    · exact ⟨m, (List.mem_filter.mp hm).1, rest⟩
    · rintro ⟨m, hm, hslot, hroot, validator, got, key⟩
      refine ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, hslot, hroot, validator, got, key⟩
      simp only [inSubcommittee, got, List.contains_iff_mem]
      rw [key]
      exact List.getElem_mem _

/-- A contribution fails for want of messages in one case only. -/
private theorem constructSyncCommitteeContribution_noMessages_iff
    {state : BeaconState preset fork}
    {committee : SyncCommittee preset} {blockRoot : Root} {subcommitteeIndex : UInt64}
    {messages : List SyncCommitteeMessage}
    -- The subcommittee index names a subnet.
    (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT) :
    -- The contribution fails for want of messages of the slot of the state on the root.
    (constructSyncCommitteeContribution state committee blockRoot subcommitteeIndex messages =
      .error (.noMessages state.slot blockRoot) ↔
        -- That case is no message of the slot of the state on the root.
        ∀ message ∈ messages, message.slot = state.slot → message.beaconBlockRoot ≠ blockRoot) ∧
      -- A failure for want of messages always names the slot of the state and the root.
      (∀ slot root, constructSyncCommitteeContribution state committee blockRoot
        subcommitteeIndex messages = .error (.noMessages slot root) →
          slot = state.slot ∧ root = blockRoot) ∧
      -- It never fails for an index out of range.
      ∀ index limit, constructSyncCommitteeContribution state committee blockRoot
        subcommitteeIndex messages ≠ .error (.indexOutOfRange index limit) := by
  by_cases empty : (messages.filter fun message =>
      message.slot = state.slot ∧ message.beaconBlockRoot = blockRoot).isEmpty
  · have failed : constructSyncCommitteeContribution state committee blockRoot subcommitteeIndex
        messages = .error (.noMessages state.slot blockRoot) := by
      simp only [constructSyncCommitteeContribution, inRange, dite_true, empty, ite_true]
      rfl
    rw [failed]
    refine ⟨iff_of_true rfl ?_, fun _ _ same => ?_, fun _ _ => by simp⟩
    · simpa [List.filter_eq_nil_iff] using empty
    · simp only [Except.error.injEq, ValidatorDutyError.noMessages.injEq] at same
      exact ⟨same.1.symm, same.2.symm⟩
  have never : ∀ fault, constructSyncCommitteeContribution state committee blockRoot
      subcommitteeIndex messages = .error fault →
        (∀ slot root, fault ≠ .noMessages slot root) ∧
          ∀ index limit, fault ≠ .indexOutOfRange index limit := by
    intro fault failed
    simp only [constructSyncCommitteeContribution, inRange, dite_true, empty,
      Bool.false_eq_true, ite_false] at failed
    rcases bind_eq_error failed with failed | ⟨keyed, -, failed⟩
    · obtain ⟨_, _, failed, -⟩ := mapM_error failed
      rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
      · obtain ⟨_, -, rfl⟩ := mapError_eq_error_iff.mp failed
        simp
      · simp [pure, Except.pure] at failed
    split at failed
    · simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at failed
      subst failed
      simp
    rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
    · obtain ⟨_, -, rfl⟩ := mapError_eq_error_iff.mp failed
      simp
    · rename_i signature
      cases signature
      · simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at failed
        subst failed
        simp
      · simp [pure, Except.pure] at failed
  have present : ¬∀ message ∈ messages, message.slot = state.slot →
      message.beaconBlockRoot ≠ blockRoot := by
    simpa [List.filter_eq_nil_iff] using empty
  exact ⟨iff_of_false (fun failed => (never _ failed).1 _ _ rfl) present,
    fun slot root failed => absurd rfl ((never _ failed).1 slot root),
    fun index limit failed => (never _ failed).2 index limit rfl⟩

/-- A contribution of members fails only for want of messages, on a signature, or at infinity. -/
private theorem constructSyncCommitteeContribution_members_error
    -- The state, the sync committee, the block root, the subcommittee, the messages and the fault.
    {state : BeaconState preset fork} {committee : SyncCommittee preset} {blockRoot : Root}
    {subcommitteeIndex : UInt64} {messages : List SyncCommitteeMessage}
    {fault : ValidatorDutyError}
    -- The subcommittee index names a subnet.
    (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT)
    -- The contribution fails on the messages of known validators with a key of the subcommittee.
    (failed : constructSyncCommitteeContribution state committee blockRoot subcommitteeIndex
      (messages.filter (inSubcommittee state
        (syncSubcommitteePubkeys committee subcommitteeIndex.toNat))) = .error fault) :
    -- The fault is the want of a message at the slot of the state on the block root.
    fault = .noMessages state.slot blockRoot ∨
      -- Or the aggregation of the signatures fails.
      (∃ error, fault = .bls error) ∨
      -- Or the aggregate signature is the point at infinity.
      fault = .aggregateAtInfinity := by
  -- Each message that passes the filter comes from a known validator whose key holds a seat.
  have seated : ∀ message ∈ messages.filter (inSubcommittee state
      (syncSubcommitteePubkeys committee subcommitteeIndex.toNat)), ∃ validator,
        getValidator state message.validatorIndex = .ok validator ∧
          ∃ seat, syncSubcommitteeKey committee subcommitteeIndex inRange seat =
            validator.pubkey := by
    intro message member
    have inside := (List.mem_filter.mp member).2
    unfold inSubcommittee at inside
    cases found : getValidator state message.validatorIndex with
    | error _ => simp [found] at inside
    | ok validator =>
      simp only [found, List.contains_iff_mem] at inside
      obtain ⟨position, below, keyAt⟩ := List.getElem_of_mem inside
      exact ⟨validator, rfl, ⟨position, Nat.lt_of_lt_of_le below (List.length_take_le _ _)⟩,
        keyAt⟩
  unfold constructSyncCommitteeContribution at failed
  simp only [inRange, dite_true] at failed
  split at failed
  · simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at failed
    exact .inl failed.symm
  rcases bind_eq_error failed with failed | ⟨keyed, keyedOk, failed⟩
  · obtain ⟨message, member, step⟩ := exists_mem_of_mapM_error failed
    obtain ⟨validator, found, -⟩ := seated message (List.mem_filter.mp member).1
    simp [found, Except.mapError, bind, Except.bind, pure, Except.pure] at step
  split at failed
  -- No message is outside the subcommittee, since its key holds a seat.
  · rename_i key other found
    obtain ⟨message, member, step⟩ := mapM_ok_mem keyedOk _ (List.mem_of_find?_eq_some found)
    obtain ⟨validator, read, step⟩ := bind_ok_iff.mp step
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, -⟩ := step
    obtain ⟨known, knownOk, seat, keyAt⟩ := seated message (List.mem_filter.mp member).1
    rw [mapError_ok_iff, knownOk, Except.ok.injEq] at read
    subst read
    have unseated := List.find?_some found
    simp at unseated
    exact absurd keyAt (unseated seat)
  rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
  · obtain ⟨error, -, rfl⟩ := mapError_eq_error_iff.mp failed
    exact .inr (.inl ⟨error, rfl⟩)
  · rename_i signature
    cases signature
    · simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at failed
      exact .inr (.inr failed.symm)
    · simp [pure, Except.pure] at failed

/-- From Altair, the contribution answer refuses with a code other than 500 in three cases only. -/
theorem produceSyncCommitteeContribution_error_iff {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {optimistic : OptimisticStore preset fork}
    {messages : List SyncCommitteeMessage} {slot : Slot} {subcommitteeIndex : UInt64}
    {root : Root} {code : Nat}
    -- The code is not 500, the code of an internal error.
    (notInternal : code ≠ 500) :
    -- The contribution answer is an error with the code `code`.
    (∃ error, produceSyncCommitteeContribution config state altair optimistic messages slot
      subcommitteeIndex root = .error error ∧ error.code = code) ↔
      -- Code 400 when the slot is not that of the state, or the index names no subnet.
      code = 400 ∧ (slot ≠ state.slot ∨ SYNC_COMMITTEE_SUBNET_COUNT ≤ subcommitteeIndex) ∨
        -- Or the slot is that of the state, and the index names a subnet.
        slot = state.slot ∧ subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT ∧
          -- Then code 503 when the root is optimistic.
          (isExecutionOptimistic config optimistic root = true ∧ code = 503 ∨
            -- Or the block of the root is verified, and the code is 404.
            isExecutionOptimistic config optimistic root = false ∧ code = 404 ∧
              -- The state holds the sync committee `committee` of the slot.
              ∃ committee, syncCommitteeAtSlot state altair slot = some committee ∧
                -- No message of the slot on the root comes from a member.
                ¬∃ message ∈ messages, message.slot = slot ∧ message.beaconBlockRoot = root ∧
                  -- A member is a known validator with a key of the subcommittee.
                  ∃ validator, getValidator state message.validatorIndex = .ok validator ∧
                    validator.pubkey ∈
                      syncSubcommitteePubkeys committee subcommitteeIndex.toNat) := by
  unfold produceSyncCommitteeContribution
  by_cases same : slot = state.slot
  swap
  · simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, @eq_comm _ 400 code]
  subst same
  by_cases inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT
  swap
  · simp [inRange, UInt64.not_lt.mp inRange, constructionError, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, @eq_comm _ 400 code]
  have notAbove := UInt64.not_le.mpr inRange
  simp only [inRange, notAbove, ↓reduceIte, ne_eq, not_true_eq_false, or_self, and_false,
    false_or, true_and]
  rw [checkBlockVerified_bind_error_iff]
  cases isExecutionOptimistic config optimistic root
  swap
  · simp
  simp only [Bool.false_eq_true, false_and, false_or, true_and]
  cases got : syncCommitteeAtSlot state altair state.slot with
  | none =>
    simp [internalError, throw, throwThe, MonadExceptOf.throw, notInternal, @eq_comm _ 500 code]
  | some committee =>
    simp only [Option.some.injEq, exists_eq_left']
    obtain ⟨noMessages, sameFields, noIndex⟩ := constructSyncCommitteeContribution_noMessages_iff
      (state := state) (committee := committee) (blockRoot := root)
      (messages := messages.filter (inSubcommittee state (syncSubcommitteePubkeys committee
        subcommitteeIndex.toNat))) inRange
    have keyed : ∀ message, inSubcommittee state (syncSubcommitteePubkeys committee
        subcommitteeIndex.toNat) message = true ↔
        ∃ validator, getValidator state message.validatorIndex = .ok validator ∧
          validator.pubkey ∈ syncSubcommitteePubkeys committee subcommitteeIndex.toNat := by
      intro message
      unfold inSubcommittee
      cases getValidator state message.validatorIndex <;> simp
    have convert : (¬∃ message ∈ messages, message.slot = state.slot ∧
        message.beaconBlockRoot = root ∧
          ∃ validator, getValidator state message.validatorIndex = .ok validator ∧
            validator.pubkey ∈ syncSubcommitteePubkeys committee subcommitteeIndex.toNat) ↔
        constructSyncCommitteeContribution state committee root subcommitteeIndex
          (messages.filter (inSubcommittee state (syncSubcommitteePubkeys committee
            subcommitteeIndex.toNat))) = .error (.noMessages state.slot root) := by
      rw [noMessages]
      simp only [List.mem_filter, keyed]
      constructor
      · rintro absent message ⟨member, validator, found, key⟩ sameSlot sameRoot
        exact absent ⟨message, member, sameSlot, sameRoot, validator, found, key⟩
      · rintro absent ⟨message, member, sameSlot, sameRoot, validator, found, key⟩
        exact absent message ⟨member, validator, found, key⟩ sameSlot sameRoot
    rw [convert]
    cases built : constructSyncCommitteeContribution state committee root subcommitteeIndex
        (messages.filter (inSubcommittee state (syncSubcommitteePubkeys committee
          subcommitteeIndex.toNat))) with
    | ok contribution => simp [pure, Except.pure]
    | error fault =>
      cases fault
      case indexOutOfRange index limit => exact absurd built (noIndex index limit)
      case noMessages slot blockRoot =>
        obtain ⟨rfl, rfl⟩ := sameFields slot blockRoot built
        simp [throw, throwThe, MonadExceptOf.throw, noMatchError, @eq_comm _ 404 code]
      all_goals simp [throw, throwThe, MonadExceptOf.throw, constructionError,
        internalError, notInternal, @eq_comm _ 500 code]

/-- From Altair, the contribution answer refuses with code 500 in two cases only. -/
theorem produceSyncCommitteeContribution_internal_iff {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {optimistic : OptimisticStore preset fork}
    {messages : List SyncCommitteeMessage} {slot : Slot} {subcommitteeIndex : UInt64}
    {root : Root} :
    -- The contribution answer refuses with code 500, the code of an internal error.
    (∃ error, produceSyncCommitteeContribution config state altair optimistic messages slot
      subcommitteeIndex root = .error error ∧ error.code = 500) ↔
      -- The slot is that of the state, and the index names a subnet.
      slot = state.slot ∧ subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT ∧
        -- The block of the root is verified, not optimistic.
        isExecutionOptimistic config optimistic root = false ∧
        -- The state holds no sync committee of the slot, possible only if the next slot overflows.
        (syncCommitteeAtSlot state altair slot = none ∨
          -- Or the state holds the sync committee `committee` of the slot.
          ∃ committee, syncCommitteeAtSlot state altair slot = some committee ∧
            -- The contribution of the messages of members fails on a signature.
            ((∃ fault, constructSyncCommitteeContribution state committee root subcommitteeIndex
              (messages.filter (inSubcommittee state
                (syncSubcommitteePubkeys committee subcommitteeIndex.toNat))) =
              .error (.bls fault)) ∨
            -- Or its aggregate signature is the point at infinity.
            constructSyncCommitteeContribution state committee root subcommitteeIndex
              (messages.filter (inSubcommittee state
                (syncSubcommitteePubkeys committee subcommitteeIndex.toNat))) =
              .error .aggregateAtInfinity)) := by
  unfold produceSyncCommitteeContribution
  by_cases same : slot = state.slot
  swap
  · simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  subst same
  by_cases inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT
  swap
  · simp [inRange, constructionError, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  simp only [inRange, ↓reduceIte, true_and]
  rw [checkBlockVerified_bind_error_iff]
  cases isExecutionOptimistic config optimistic root
  swap
  · simp
  simp only [Bool.false_eq_true, false_and, false_or, true_and]
  cases got : syncCommitteeAtSlot state altair state.slot with
  | none => simp [internalError, throw, throwThe, MonadExceptOf.throw]
  | some committee =>
    simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_or]
    cases built : constructSyncCommitteeContribution state committee root subcommitteeIndex
        (messages.filter (inSubcommittee state (syncSubcommitteePubkeys committee
          subcommitteeIndex.toNat))) with
    | ok contribution => simp [pure, Except.pure]
    | error fault =>
      rcases constructSyncCommitteeContribution_members_error inRange built with
        rfl | ⟨error, rfl⟩ | rfl
      · simp [throw, throwThe, MonadExceptOf.throw, noMatchError]
      · simp [throw, throwThe, MonadExceptOf.throw, constructionError, internalError]
      · simp [throw, throwThe, MonadExceptOf.throw, constructionError, internalError]

/-! ## Responses -/

/-- The aggregate response refuses with a code exactly when the answer does. -/
theorem aggregateAttestationResponse_error_iff
    -- The state, the optimistic store, the collected attestations and the request.
    {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {attestations : List (Attestation preset fork)}
    {singles : List (SingleAttestation fork)} {dataRoot : Root} {slot : Slot}
    {committeeIndex : CommitteeIndex}
    -- The code is not 500, the code of an internal error.
    {code : Nat} (notInternal : code ≠ 500) :
    -- The response refuses with the code `code`.
    (∃ error, aggregateAttestationResponse config state optimistic attestations singles dataRoot
      slot committeeIndex = .error error ∧ error.code = code) ↔
      -- The aggregate answer refuses with that same code.
      ∃ error, aggregateAttestation config state optimistic attestations singles dataRoot slot
        committeeIndex = .error error ∧ error.code = code := by
  unfold aggregateAttestationResponse versioned
  exact apiJsonOr500_bind_error_iff notInternal

/-- From Altair, the contribution response refuses with a code exactly when the answer does. -/
theorem syncCommitteeContributionResponse_error_iff
    -- The state.
    {state : BeaconState preset fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The optimistic store, the messages, the slot, the subcommittee and the root.
    {optimistic : OptimisticStore preset fork}
    {messages : List SyncCommitteeMessage} {slot : Slot} {subcommitteeIndex : UInt64}
    {root : Root}
    -- The code is not 500, the code of an internal error.
    {code : Nat} (notInternal : code ≠ 500) :
    -- The response refuses with the code `code`.
    (∃ error, syncCommitteeContributionResponse config state optimistic messages slot
      subcommitteeIndex root = .error error ∧ error.code = code) ↔
      -- The contribution answer refuses with that same code.
      ∃ error, produceSyncCommitteeContribution config state altair optimistic messages slot
        subcommitteeIndex root = .error error ∧ error.code = code := by
  rw [syncCommitteeContributionResponse, dite_eq_left altair]
  exact apiJsonOr500_bind_error_iff notInternal

/-- Before Altair, the contribution response is the error with code 400 that names Altair.

It needs a fork before Altair. -/
theorem syncCommitteeContributionResponse_of_lt_altair {state : BeaconState preset fork}
    {optimistic : OptimisticStore preset fork} {messages : List SyncCommitteeMessage}
    {slot : Slot} {subcommitteeIndex : UInt64} {root : Root} (early : fork < .altair) :
    syncCommitteeContributionResponse config state optimistic messages slot subcommitteeIndex root =
      .error (beforeForkError "sync committee contribution" .altair) := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le.2 early
  simp [syncCommitteeContributionResponse, notAltair]

/-- The attestation data response refuses exactly when the answer does, with the same error. -/
theorem attestationDataResponse_eq_error_iff {config : Config} {store : Store preset}
    {optimistic : OptimisticStore preset fork} {slot : Slot} {committeeIndex : CommitteeIndex}
    {error : ErrorMessage} :
    attestationDataResponse config store optimistic slot committeeIndex = .error error ↔
      produceAttestationData config store optimistic slot committeeIndex = .error error := by
  unfold attestationDataResponse
  exact apiJsonOr500_bind_eq_error_iff fun data _ => toApiJson_total data

/-- The payload attestation data response refuses exactly when the answer does, with its error. -/
theorem payloadAttestationDataResponse_eq_error_iff {config : Config} {store : Store preset}
    {slot : Slot} {payloadPresent blobDataAvailable : Bool} {error : ErrorMessage} :
    payloadAttestationDataResponse config fork store slot payloadPresent blobDataAvailable =
        .error error ↔
      producePayloadAttestationData config fork store slot payloadPresent blobDataAvailable =
        .error error := by
  unfold payloadAttestationDataResponse
  cases answer :
      producePayloadAttestationData config fork store slot payloadPresent blobDataAvailable with
  | error fault => simp [bind, Except.bind]
  | ok data =>
    cases data with
    | none => simp [bind, Except.bind, pure, Except.pure]
    | some data =>
      obtain ⟨document, wrote⟩ := toApiJson_total data
      simp [versioned, apiJsonOr500, wrote, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The aggregate response refuses exactly when the answer does, with the same error. -/
theorem aggregateAttestationResponse_eq_error_iff
    -- The preset has at least one committee per slot.
    [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    -- The state, the optimistic store, the collected attestations, the request and the error.
    {state : BeaconState preset fork} {optimistic : OptimisticStore preset fork}
    {attestations : List (Attestation preset fork)} {singles : List (SingleAttestation fork)}
    {dataRoot : Root} {slot : Slot} {committeeIndex : CommitteeIndex} {error : ErrorMessage} :
    -- The response refuses with the error `error`.
    aggregateAttestationResponse config state optimistic attestations singles dataRoot slot
        committeeIndex = .error error ↔
      -- The aggregate answer refuses with that same error.
      aggregateAttestation config state optimistic attestations singles dataRoot slot
        committeeIndex = .error error := by
  unfold aggregateAttestationResponse
  exact versioned_eq_error_iff fun aggregate _ => toApiJson_total aggregate

/-- From Altair, the contribution response refuses exactly when the answer does, with its error. -/
theorem syncCommitteeContributionResponse_eq_error_iff
    -- The preset has sync subcommittees that are not empty.
    [NeZero (syncSubcommitteeSize preset)]
    -- The state.
    {state : BeaconState preset fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The optimistic store, the messages, the slot, the subcommittee, the root and the error.
    {optimistic : OptimisticStore preset fork} {messages : List SyncCommitteeMessage}
    {slot : Slot} {subcommitteeIndex : UInt64} {root : Root} {error : ErrorMessage} :
    -- The response refuses with the error `error`.
    syncCommitteeContributionResponse config state optimistic messages slot subcommitteeIndex root =
        .error error ↔
      -- The contribution answer refuses with that same error.
      produceSyncCommitteeContribution config state altair optimistic messages slot
        subcommitteeIndex root = .error error := by
  rw [syncCommitteeContributionResponse, dite_eq_left altair]
  exact apiJsonOr500_bind_eq_error_iff fun contribution _ => toApiJson_total contribution

end EthLib.Consensus.BeaconApi
