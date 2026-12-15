module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryCount
-- The proof uses the private bands of hysteresis at the PQ entry state.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryCount
-- The proof uses the private queue frames of a block and of an upgrade.
import all EthLib.Consensus.Proofs.Transition.PendingConsolidations

/-!
# The excess of the pending consolidation sources at the PQ entry state

A consolidation request is dropped while the pending consolidations are at their limit.

No other step appends to them, so along a run from genesis they never exceed that limit.

The PQ entry state is at the first slot of an epoch, so each balance is within the upward band.

So each counted source has an excess below one upward band, and there are at most the limit of them.

The drop at the limit is one rule of the consolidation request of [EIP-7251], from Electra on.

Gloas and PQ keep it unchanged, so the limit holds at every fork, although the list is progressive.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Electra, the pending consolidations have at most `bound` entries. -/
private def SizeBounded (bound : Nat) {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, (s.pendingConsolidations electra).data.size ≤ bound

/-- A larger bound holds too. -/
private theorem SizeBounded.mono {bound larger : Nat} {f : Fork} {s : BeaconState preset f}
    (holds : SizeBounded bound s) (le : bound ≤ larger) : SizeBounded larger s :=
  fun electra => (holds electra).trans le

/-- A step that keeps the queue keeps it within the limit. -/
private theorem SizeBounded.of_same {bound : Nat} {f : Fork} {s t : BeaconState preset f}
    (same : SamePendingQueue s t) (holds : SizeBounded bound s) : SizeBounded bound t :=
  fun electra => by
  unfold SamePendingQueue at same
  rw [same]
  exact holds electra

/-- A consolidation request keeps the queue, or appends one entry when it is not at the limit. -/
private theorem request_size {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    (t.pendingConsolidations electra).data.size ≤ (s.pendingConsolidations electra).data.size ∨
      (t.pendingConsolidations electra).data.size =
          (s.pendingConsolidations electra).data.size + 1 ∧
        (s.pendingConsolidations electra).data.size ≠
          preset.PENDING_CONSOLIDATIONS_LIMIT.toNat := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact .inl (Nat.le_refl _)
  · have same := (QueueKept.compounding switched).queue
    unfold SamePendingQueue at same
    rw [same]
    exact .inl (Nat.le_refl _)
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have data := appendWithinLimit_data run.pendingOk
    have queueEq := (QueueKept.setValidator run.writtenOk).queue
    change run.written.pendingConsolidations = s.pendingConsolidations at queueEq
    have room := accepted.room
    right
    change run.pending.data.size = _ ∧ _
    rw [data, Array.size_push, queueEq]
    exact ⟨rfl, room⟩

/-- A consolidation request appends only below the limit. -/
private theorem SizeBounded.request {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (holds : SizeBounded preset.PENDING_CONSOLIDATIONS_LIMIT.toNat s)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    SizeBounded preset.PENDING_CONSOLIDATIONS_LIMIT.toNat t := by
  intro witness
  have below := holds witness
  rcases request_size ok with smaller | ⟨grown, room⟩ <;> omega


/-- An epoch keeps the queue within the limit, since its pass only drops a front. -/
private theorem SizeBounded.epoch {bound : Nat} {f : Fork} {s t : BeaconState preset f}
    (holds : SizeBounded bound s) (ok : processEpoch config checks s = .ok t) :
    SizeBounded bound t := by
  refine (processEpoch_trace ok).induction_on (fun _ a => SizeBounded bound a) holds ?_
  intro k _ a b computed before
  have edge := EpochStage.action_cases.mp computed
  by_cases pass : k = .pendingConsolidations
  · subst pass
    intro electra
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    obtain ⟨_, -, -, queue⟩ := processPendingConsolidations_pass edge
    have sizes := congrArg List.length queue
    simp only [Array.length_toList, List.length_drop] at sizes
    have := before electra
    omega
  · exact before.of_same (edge.samePendingQueue pass)

/-- A slot keeps the queue within the limit, with the epoch transition when it ends one. -/
private theorem SizeBounded.advance {bound : Nat} {f : Fork} {s t : BeaconState preset f}
    (holds : SizeBounded bound s) (ok : advanceSlot config checks s = .ok t) :
    SizeBounded bound t := by
  obtain ⟨⟨next, nextOk, cached, cachedOk, epoched, epochedOk⟩, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cacheEq⟩ := processSlot_ok cachedOk
  have first : SizeBounded bound cached := by rw [cacheEq]; exact holds
  obtain ⟨-, epochOk⟩ | ⟨-, rfl⟩ := processEpochIfLastSlot_cases epochedOk
  · have done : SizeBounded bound epoched := first.epoch epochOk
    exact done
  · exact first

/-- An upgrade keeps the queue within the limit: Electra starts it empty, and later ones carry it.
-/
private theorem SizeBounded.upgrade {bound : Nat} {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : SizeBounded bound pre.state) (ok : upgradeNext config checks pre = .ok post) :
    SizeBounded bound post.val.state :=
  upgradeNext_pending (P := fun s => SizeBounded bound s)
    (fun _ before electra => absurd electra (Nat.not_le_of_lt before))
    (fun _ _ empty electra => by
      rw [← Array.length_toList, empty electra]
      exact Nat.zero_le _)
    (fun {_ _ _ _} electra later _ _ _ _ queue _ held _ => by
      rw [queue]
      exact held electra)
    (fun _ _ queue held _ => by
      rw [queue]
      exact held (by decide))
    holds ok

/-- A slot keeps every bound on the queue, with the upgrades it crosses. -/
private theorem SizeBounded.slot {bound : Nat} {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (holds : SizeBounded bound x.state) :
    SizeBounded bound y.state := by
  obtain ⟨advanced, slotOk, upgraded⟩ := bind_ok_iff.mp ok
  exact processUpgrades_induction (property := fun z => SizeBounded bound z.state)
    (fun held stepOk => held.upgrade stepOk) (forked := ⟨_, advanced⟩) (holds.advance slotOk)
    upgraded

/-- A step keeps the queue within the limit. -/
private theorem SizeBounded.step {x y : ForkedBeaconState preset}
    (step : Step config checks x y)
    (holds : SizeBounded preset.PENDING_CONSOLIDATIONS_LIMIT.toNat x.state) :
    SizeBounded preset.PENDING_CONSOLIDATIONS_LIMIT.toNat y.state := by
  cases step with
  | slot ok => exact holds.slot ok
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    -- Before Electra there is no queue, and from it a block appends only through requests.
    intro electra
    exact processBlock_kept (fun s => SizeBounded preset.PENDING_CONSOLIDATIONS_LIMIT.toNat s)
      (fun h ok => h.request ok)
      (fun queue _ _ _ h => h.of_same queue.queue) electra holds run.processedOk electra

/-- Along a run from genesis, the queue stays within the limit. -/
private theorem sizeBounded_of_run {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) :
    SizeBounded preset.PENDING_CONSOLIDATIONS_LIMIT.toNat x.state := by
  induction run with
  | nil =>
    have notElectra : ¬ Fork.pectra ≤ _ :=
      Nat.not_le_of_lt (Nat.lt_trans genesis.before (by decide))
    exact fun electra => absurd electra notElectra
  | snoc _ step ih => exact ih.step step

/-- A fold of consolidation requests appends at most one entry for each request. -/
private theorem SizeBounded.requests {f : Fork} {electra : .pectra ≤ f} :
    ∀ {requests : List ConsolidationRequest} {s t : BeaconState preset f} {bound : Nat},
      SizeBounded bound s →
      requests.foldlM (processConsolidationRequest config · electra ·) s = .ok t →
      SizeBounded (bound + requests.length) t
  | [], _, _, _, holds, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact holds
  | _ :: _, _, _, bound, holds, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, rest⟩ := ok
    have grown : SizeBounded (bound + 1) middle := fun witness => by
      have below := holds witness
      rcases request_size first with smaller | ⟨larger, -⟩ <;> omega
    have := SizeBounded.requests grown rest
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]

/-- A block appends at most the consolidation requests of one payload.

Before Gloas they are those of its body, and from Gloas those of the payload of its parent. -/
private theorem SizeBounded.block {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} {bound : Nat}
    (holds : SizeBounded bound s) (ok : processBlock config checks engine s block = .ok t) :
    SizeBounded (bound + preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat) t := by
  by_cases electra : .pectra ≤ f
  swap
  · exact fun later => absurd later electra
  -- A step that keeps the queue keeps each bound on it.
  let Kept (a b : BeaconState preset f) : Prop := ∀ n, SizeBounded n a → SizeBounded n b
  have refl (a : BeaconState preset f) : Kept a a := fun _ => id
  have trans {a b c : BeaconState preset f} (one : Kept a b) (two : Kept b c) : Kept a c :=
    fun n held => two n (one n held)
  have same {a b : BeaconState preset f} (queue : SamePendingQueue a b) : Kept a b :=
    fun _ held => held.of_same queue
  have folds {α : Type}
      {g : BeaconState preset f → α → Except TransitionError (BeaconState preset f)}
      (each : ∀ a x b, g a x = .ok b → Kept a b) {items : List α} {a b : BeaconState preset f}
      (ok : items.foldlM g a = .ok b) : Kept a b :=
    foldlM_ok_rel Kept refl trans each ok
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  -- The header, the execution part, the RANDAO reveal and the vote keep the queue.
  have input : Kept run.input.parented run.input.result := by
    have headed : Kept run.input.parented run.input.headed := by
      obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq run.input.headedOk
      rw [headedEq]
      exact same rfl
    have executed : Kept run.input.headed run.input.executed := by
      by_cases bellatrix : .bellatrix ≤ f
      · exact same (SamePendingQueue.blockExecution (run.input.executedOk bellatrix))
      · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
        exact refl _
    have revealed : Kept run.input.executed run.input.revealed := by
      obtain ⟨_, revealedEq⟩ := processRandao_eq run.input.revealedOk
      rw [revealedEq]
      exact same rfl
    have voted : Kept run.input.revealed run.input.voted := by
      by_cases early : f < .hegota
      · obtain ⟨_, _, votedEq⟩ := processEth1Data_eq (run.input.votedOk early)
        rw [← votedEq]
        exact same rfl
      · rw [run.input.votedSkipped (Nat.le_of_not_lt early)]
        exact refl _
    exact trans headed (trans executed (trans revealed voted))
  -- The sync aggregate keeps the queue.
  have synced : Kept run.operated run.result :=
    run.syncedStep_of Kept refl fun _ ok => by
      obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq ok
      rw [syncedEq]
      exact same rfl
  by_cases gloas : .glamsterdam ≤ f
  · -- From Gloas the payload of the parent appends at most the requests of one payload.
    have paid : SizeBounded (bound + preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat)
        run.input.parented := by
      rcases processParentExecutionPayload_ok (run.input.parentedOk gloas) with
        ⟨-, -, emptyEq⟩ |
        ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations,
          validatorRecords, builderRecords, _, _, settledOk, depositsOk, withdrawalsOk,
          consolidationsOk, buildersOk, exitsOk, -, -, requestedOk, -, fullEq⟩
      · rw [emptyEq]
        exact holds.mono (Nat.le_add_right _ _)
      · have settledEq := settleParentPayment_eq settledOk
        have first : Kept s settled := same (by rw [settledEq]; rfl)
        have deposits := folds (fun _ _ _ ok => same (SamePendingQueue.depositRequest ok))
          depositsOk
        have withdrawals := folds (fun _ _ _ ok => same (SamePendingQueue.withdrawalRequest ok))
          withdrawalsOk
        have consolidated := SizeBounded.requests
          (withdrawals _ (deposits _ (first _ holds))) consolidationsOk
        -- The builder requests write only the builders and their records.
        have builders := folds (fun _ _ _ ok => by
          obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
          exact same rfl) buildersOk
        have exits := folds (fun _ _ _ ok => by
          obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
          exact same rfl) exitsOk
        have voluntary := processParentVoluntaryExits_rel Kept refl trans
          (fun ok => same (SamePendingQueue.voluntaryExitRequest ok)) requestedOk
        have count := (block.body.parentExecutionRequests gloas).consolidations.size_le_limit
        rw [fullEq]
        refine (voluntary _ (exits _ (builders _ consolidated))).mono ?_
        simp only [Array.length_toList]
        omega
    obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
      processOperations_folds_of Kept refl trans
        (fun ok => same (SamePendingQueue.deposit electra ok))
        (fun ok => same (SamePendingQueue.voluntary ok))
        (fun ok => same (SamePendingQueue.bls ok))
        (fun {_ _ _ early} _ => absurd gloas (Nat.not_le_of_lt early.2)) run.operatedOk
    have proposers := folds (fun _ _ _ ok => same (SamePendingQueue.proposer ok)) proposersOk
    have slashings := folds (fun _ _ _ ok => same (SamePendingQueue.attester ok)) slashingsOk
    have attested := folds (fun _ _ _ ok => same (SamePendingQueue.attestation electra ok))
      attestedOk
    exact synced _ (rest _ (attested _ (slashings _ (proposers _ (input _ paid)))))
  · -- Before Gloas the requests of the body run last among the operations.
    have early := Nat.lt_of_not_le gloas
    have parented : Kept s run.input.parented := by
      rw [run.input.parentedBefore early]
      exact refl _
    obtain ⟨_, _, _, _, _, _, changed, -, -, proposersOk, slashingsOk, attestedOk,
      depositedOk, exitedOk, changedOk, requestsOk⟩ :=
      processOperations_preGloas_folds early run.operatedOk
    have proposers := folds (fun _ _ _ ok => same (SamePendingQueue.proposer ok)) proposersOk
    have slashings := folds (fun _ _ _ ok => same (SamePendingQueue.attester ok)) slashingsOk
    have attested := folds (fun _ _ _ ok => same (SamePendingQueue.attestation electra ok))
      attestedOk
    have middle := processOperations_depositsExitsChanges_of Kept refl trans
      (fun ok => same (SamePendingQueue.deposit electra ok))
      (fun ok => same (SamePendingQueue.voluntary ok))
      (fun ok => same (SamePendingQueue.bls ok)) depositedOk exitedOk changedOk
    rw [dite_eq_left electra] at requestsOk
    simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at requestsOk
    obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := requestsOk
    have deposits := folds (fun _ _ _ ok => same (SamePendingQueue.depositRequest ok)) depositsOk
    have withdrawals := folds (fun _ _ _ ok => same (SamePendingQueue.withdrawalRequest ok))
      withdrawalsOk
    have consolidated := SizeBounded.requests (withdrawals _ (deposits _ (middle _
      (attested _ (slashings _ (proposers _ (input _ (parented _ holds)))))))) consolidationsOk
    have count := (block.body.executionRequests ⟨electra, early⟩).consolidations.size_le early
    refine synced _ (consolidated.mono ?_)
    simp only [Array.length_toList]
    omega

/-- Along a run, the queue grows by at most the requests of one payload for each block. -/
private theorem SizeBounded.run {x u : ForkedBeaconState preset} (run : Run config checks x u)
    {bound : Nat} (holds : SizeBounded bound x.state) :
    SizeBounded (bound + preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * run.blockCount)
      u.state := by
  induction run with
  | nil => exact holds
  | snoc pre step ih =>
    cases step with
    | slot ok => exact ih.slot ok
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have grown := ih.block blockRun.processedOk
      simp only [Run.blockCount]
      rwa [Nat.mul_succ, ← Nat.add_assoc]

/-- Along a run from genesis, the pending consolidations never exceed their limit. -/
theorem _root_.EthLib.Consensus.Run.pendingConsolidations_size_le {g u : ForkedBeaconState preset}
    (run : Run config checks g u) (genesis : Genesis config checks g)
    (electra : .pectra ≤ u.fork) :
    (u.state.pendingConsolidations electra).data.size ≤
      preset.PENDING_CONSOLIDATIONS_LIMIT.toNat :=
  sizeBounded_of_run run genesis electra

/-- The excess of the pending sources at the PQ entry state is at most an upward band per entry. -/
private theorem pendingSourceExcess_le_size {g s t : ForkedBeaconState preset}
    (run : Run config checks g s) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (activation : ActivationWithinMaxEffective preset)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) (high : Nat) (electra : .pectra ≤ t.fork) :
    pendingSourceExcess t high ≤
      (t.state.pendingConsolidations electra).data.size * preset.upwardBand := by
  obtain ⟨hysteresis, -⟩ := hysteresis_of_enterPq run genesis caps bands activation crossing early
    entered
  -- Below its cap a source has its balance within the upward band, and at its cap no excess.
  have each : ∀ term ∈ (t.state.pendingConsolidations electra).data.toList.map (fun c =>
      match t.state.validators.data[c.sourceIndex.toNat]? with
      | none => 0
      | some v =>
        if !isActiveValidator v (getCurrentEpoch t.state) &&
            decide (v.withdrawableEpoch.toNat ≤ horizonEnd t high) then
          min (actualBalanceAt t c.sourceIndex.toNat)
            (maxEffectiveBalanceAtFork preset t.fork v).toNat - v.effectiveBalance.toNat
        else 0), term ≤ preset.upwardBand := by
    intro term member
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp member
    cases found : t.state.validators.data[c.sourceIndex.toNat]? with
    | none => simp
    | some v =>
      simp only
      split
      · cases read : t.state.balances.data[c.sourceIndex.toNat]? with
        | none =>
          -- With no balance the capped value is zero.
          simp [actualBalanceAt, read]
        | some b =>
          simp only [actualBalanceAt, read, Option.map_some, Option.getD_some]
          by_cases below : v.effectiveBalance < maxEffectiveBalanceAtFork preset t.fork v
          · have up := hysteresis.up _ v b found read below
            omega
          · have atCap := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp below)
            omega
      · exact Nat.zero_le _
  have summed := List.sum_le_length_nsmul _ _ each
  simp only [List.length_map, Array.length_toList, smul_eq_mul] at summed
  simp only [pendingSourceExcess, electra, ↓reduceDIte]
  exact summed

/-- The excess of the pending sources at the PQ entry state is at most an upward band per entry.

There are at most the limit of pending consolidations. -/
theorem pendingSourceExcess_le_of_enterPq {g s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `s`.
    (run : Run config checks g s) (genesis : Genesis config checks g)
    -- The preset orders its caps, and one increment is within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The activation balance is within the largest effective balance.
    (activation : ActivationWithinMaxEffective preset)
    -- The slot after `s` enters PQ at `t`.
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) (high : Nat) :
    pendingSourceExcess t high ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat * preset.upwardBand := by
  have electra : Fork.pectra ≤ t.fork := Nat.le_trans (by decide) entered
  have size := (run.snoc (.slot crossing)).pendingConsolidations_size_le genesis electra
  exact (pendingSourceExcess_le_size run genesis caps bands activation crossing early entered high
    electra).trans (Nat.mul_le_mul_right _ size)

/-- The number of pending consolidations at `x`, and zero before Electra. -/
def pendingConsolidationCount (x : ForkedBeaconState preset) : Nat :=
  if electra : .pectra ≤ x.fork then (x.state.pendingConsolidations electra).data.size else 0

/-- From Electra, the excess of the counted sources at the PQ entry state grows with the requests.

Each counted source has an excess below one upward band.

Each is pending at `x`, or a consolidation request of the branch appended it.

A slot appends at most the requests of one payload. -/
theorem pendingSourceExcess_le_growth_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, one increment is within the upward band of hysteresis.
    --
    -- The activation balance is within the cap.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (activation : ActivationWithinMaxEffective preset)
    -- It has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    pendingSourceExcess t high ≤
      preset.upwardBand * (pendingConsolidationCount x +
        preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * preset.SLOTS_PER_EPOCH.toNat *
          (driftHorizon x high + 1)) := by
  have toPq : Fork.pectra ≤ t.fork := Nat.le_trans (by decide) entered
  -- Each counted source at `t` has an excess below one upward band.
  have excess := pendingSourceExcess_le_size (shared.append tail) genesis caps bands activation
    crossing early entered high toPq
  -- The queue at `t` holds the entries at `x` and at most one payload of requests per block.
  have start : SizeBounded (pendingConsolidationCount x) x.state := fun witness => by
    unfold pendingConsolidationCount
    rw [dite_eq_left electra]
  have grown := SizeBounded.run (tail.snoc (.slot crossing)) start toPq
  -- The branch has at most one block for each slot of the epochs that it touches.
  have blocks := (tail.snoc (.slot crossing)).blockCount_le_epochs (by omega)
  have epochs : (getCurrentEpoch t.state).toNat + 1 - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high + 1 := by
    unfold driftHorizon
    omega
  have scaled := Nat.mul_le_mul_left preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat
    (blocks.trans (Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat epochs))
  have reordered : preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
      ((driftHorizon x high + 1) * preset.SLOTS_PER_EPOCH.toNat) =
      preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * preset.SLOTS_PER_EPOCH.toNat *
        (driftHorizon x high + 1) := by
    ring
  refine excess.trans ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

end EthLib.Consensus.DirectSafety
