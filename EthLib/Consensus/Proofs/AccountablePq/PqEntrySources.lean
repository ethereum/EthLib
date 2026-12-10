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

/-- From Electra, the pending consolidations are within their limit. -/
private def SizeBounded {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f,
    (s.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat

/-- A step that keeps the queue keeps it within the limit. -/
private theorem SizeBounded.of_same {f : Fork} {s t : BeaconState preset f}
    (same : SamePendingQueue s t) (holds : SizeBounded s) : SizeBounded t := fun electra => by
  unfold SamePendingQueue at same
  rw [same]
  exact holds electra

/-- A consolidation request appends only below the limit. -/
private theorem SizeBounded.request {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest} (holds : SizeBounded s)
    (ok : processConsolidationRequest config s electra request = .ok t) : SizeBounded t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact holds
  · exact holds.of_same (QueueKept.compounding switched).queue
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have data := appendWithinLimit_data run.pendingOk
    have queueEq := (QueueKept.setValidator run.writtenOk).queue
    change run.written.pendingConsolidations = s.pendingConsolidations at queueEq
    have room := accepted.room
    have below := holds electra
    intro witness
    change run.pending.data.size ≤ _
    rw [data, Array.size_push, queueEq]
    omega


/-- An epoch keeps the queue within the limit, since its pass only drops a front. -/
private theorem SizeBounded.epoch {f : Fork} {s t : BeaconState preset f}
    (holds : SizeBounded s) (ok : processEpoch config checks s = .ok t) : SizeBounded t := by
  refine (processEpoch_trace ok).induction_on (fun _ a => SizeBounded a) holds ?_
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
private theorem SizeBounded.advance {f : Fork} {s t : BeaconState preset f}
    (holds : SizeBounded s) (ok : advanceSlot config checks s = .ok t) : SizeBounded t := by
  obtain ⟨⟨next, nextOk, cached, cachedOk, epoched, epochedOk⟩, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cacheEq⟩ := processSlot_ok cachedOk
  have first : SizeBounded cached := by rw [cacheEq]; exact holds
  obtain ⟨-, epochOk⟩ | ⟨-, rfl⟩ := epochIfLast_cases epochedOk
  · have done : SizeBounded epoched := first.epoch epochOk
    exact done
  · exact first

/-- An upgrade keeps the queue within the limit: Electra starts it empty, and later ones carry it.
-/
private theorem SizeBounded.upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : SizeBounded pre.state) (ok : upgradeNext config checks pre = .ok post) :
    SizeBounded post.val.state :=
  upgradeNext_pending (P := fun s => SizeBounded s)
    (fun _ before electra => absurd electra (Nat.not_le_of_lt before))
    (fun _ empty electra => by
      rw [← Array.length_toList, empty electra]
      exact Nat.zero_le _)
    (fun {_ _ _ _} electra later _ _ _ _ queue _ held _ => by
      rw [queue]
      exact held electra)
    (fun _ _ queue held _ => by
      rw [queue]
      exact held (by decide))
    holds ok

/-- A step keeps the queue within the limit. -/
private theorem SizeBounded.step {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (holds : SizeBounded x.state) : SizeBounded y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgraded⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (property := fun z => SizeBounded z.state)
      (fun held stepOk => held.upgrade stepOk) (forked := ⟨_, advanced⟩) (holds.advance slotOk)
      upgraded
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    -- Before Electra there is no queue, and from it a block appends only through requests.
    intro electra
    exact processBlock_kept (fun s => SizeBounded s) (fun h ok => h.request ok)
      (fun queue _ _ _ h => h.of_same queue.queue) electra holds run.processedOk electra

/-- Along a run from genesis, the queue stays within the limit. -/
private theorem sizeBounded_of_run {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) : SizeBounded x.state := by
  induction run with
  | nil =>
    have notElectra : ¬ Fork.pectra ≤ _ :=
      Nat.not_le_of_lt (Nat.lt_trans genesis.before (by decide))
    exact fun electra => absurd electra notElectra
  | snoc _ step ih => exact ih.step step

/-- Along a run from genesis, the pending consolidations never exceed their limit. -/
theorem _root_.EthLib.Consensus.Run.pendingConsolidations_size_le {g u : ForkedBeaconState preset}
    (run : Run config checks g u) (genesis : Genesis config checks g)
    (electra : .pectra ≤ u.fork) :
    (u.state.pendingConsolidations electra).data.size ≤
      preset.PENDING_CONSOLIDATIONS_LIMIT.toNat :=
  sizeBounded_of_run run genesis electra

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
  obtain ⟨hysteresis, -⟩ := hysteresis_of_enterPq run genesis caps bands activation crossing early
    entered
  have electra : Fork.pectra ≤ t.fork := Nat.le_trans (by decide) entered
  have size := (run.snoc (.slot crossing)).pendingConsolidations_size_le genesis electra
  -- Below its cap a source has its balance within the upward band, and at its cap no excess.
  have each : ∀ term ∈ (t.state.pendingConsolidations electra).data.toList.map (fun c =>
      match t.state.validators.data[c.sourceIndex.toNat]? with
      | none => 0
      | some v =>
        if !isActiveValidator v (getCurrentEpoch t.state) &&
            decide (v.withdrawableEpoch.toNat ≤ horizonEnd t high) then
          min (actualBalanceAt t c.sourceIndex.toNat)
            (withdrawalMaxEffectiveBalance preset t.fork v).toNat - v.effectiveBalance.toNat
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
          by_cases below : v.effectiveBalance < withdrawalMaxEffectiveBalance preset t.fork v
          · have up := hysteresis.up _ v b found read below
            omega
          · have atCap := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp below)
            omega
      · exact Nat.zero_le _
  have summed := List.sum_le_length_nsmul _ _ each
  simp only [List.length_map, Array.length_toList, smul_eq_mul] at summed
  simp only [pendingSourceExcess, electra, ↓reduceDIte]
  exact summed.trans (Nat.mul_le_mul_right _ size)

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
  sorry

end EthLib.Consensus.DirectSafety
