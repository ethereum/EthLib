module

public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# PQ attestation replay

One successful attestation fills the earned participation flags of its attesters.
Processing it again in the same context adds no proposer reward and carries no
new attester weight. The resulting beacon state is the same.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

private theorem saturatedFlag_replay {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) (total : Gwei) (earned : List UInt64)
    (index : ValidatorIndex) (flags : ParticipationFlags) (numerator : Gwei)
    (saturated : ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, flag.val.toUInt64 ∈ earned →
      hasFlag flags flag.val.toUInt64 = true) :
    ∀ fs : List (Fin PARTICIPATION_FLAG_WEIGHTS.length),
      fs.foldlM (addFlagReward state total earned index) (flags, numerator) = .ok (flags, numerator) := by
  intro fs
  induction fs with
  | nil => rfl
  | cons flag rest ih =>
    have hNo : ¬(flag.val.toUInt64 ∈ earned ∧ hasFlag flags flag.val.toUInt64 = false) := by
      rintro ⟨hm, hf⟩
      rw [saturated flag hm] at hf
      cases hf
    have hStep : addFlagReward state total earned index (flags, numerator) flag =
        .ok (flags, numerator) := by
      simp [addFlagReward, hNo, pure, Except.pure]
    rw [List.foldlM_cons, hStep]
    exact ih

private theorem saturatedAttester_replay {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) (total : Gwei) (earned : List UInt64)
    (participation : EpochParticipation preset fork) (numerator : Gwei)
    (index : ValidatorIndex) (flags : ParticipationFlags)
    (hFlags : participation.data[index.toNat]? = some flags)
    (saturated : ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, flag.val.toUInt64 ∈ earned →
      hasFlag flags flag.val.toUInt64 = true) :
    addAttesterFlags state total earned (participation, numerator) index =
      .ok (participation, numerator) := by
  have inside : index.toNat < participation.data.size := by
    by_contra hn
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt hn)] at hFlags
  have hFlags' : participation.data[index.toNat] = flags := by
    rw [Array.getElem?_eq_getElem inside] at hFlags
    exact Option.some.inj hFlags
  unfold addAttesterFlags
  dsimp only
  rw [dite_eq_left inside, hFlags', saturatedFlag_replay state total earned index flags numerator
    saturated]
  simp only [bind, Except.bind, pure, Except.pure, ← hFlags', Array.set_getElem_self]

/-- A successful fold sets each earned flag for each distinct attester, so a replay
keeps the resulting participation vector and its replay numerator. -/
theorem attestationFlagFold_replay {preset : Preset} {fork : Fork}
    {state replayState : BeaconState preset fork} {total : Gwei} (replayTotal : Gwei)
    {earned : List UInt64} {attesters : List ValidatorIndex}
    {before after : EpochParticipation preset fork} {numerator gain replayNumerator : Gwei}
    (distinct : (attesters.map UInt64.toNat).Nodup)
    (first : attesters.foldlM (addAttesterFlags state total earned) (before, numerator) =
      .ok (after, gain)) :
    attesters.foldlM (addAttesterFlags replayState replayTotal earned) (after, replayNumerator) =
      .ok (after, replayNumerator) := by
  have step : ∀ index ∈ attesters,
      addAttesterFlags replayState replayTotal earned (after, replayNumerator) index =
        .ok (after, replayNumerator) := by
    intro index hm
    obtain ⟨_, flags, _, hAfter, hFlag⟩ := foldlM_addAttesterFlags_hasFlag distinct first index hm
    apply saturatedAttester_replay replayState replayTotal earned after replayNumerator index
      flags hAfter
    intro flag hf
    simp [hFlag flag, hf]
  clear first distinct
  induction attesters with
  | nil => rfl
  | cons index rest ih =>
    rw [List.foldlM_cons, step index (by simp)]
    exact ih (fun i hi => step i (List.mem_cons_of_mem _ hi))

private theorem paymentReplay_same {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool}
    {participation : EpochParticipation preset fork} {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current participation participation attesters =
      .ok after) : after = state := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  by_cases inside : attestationPaymentPosition preset current data.slot <
      (state.builderPendingPayments gloas).elements.size
  · rw [dite_eq_left inside] at computed
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨sameSlot, _, weight, weightOk, rfl⟩ := computed
    have hWeight : weight = (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot].weight := by
      split at weightOk
      · apply UInt64.toNat_inj.mp
        have hSum := foldlM_addPaymentWeight weightOk
        simp [List.map_const'] at hSum
        exact hSum
      · exact (Except.ok.inj weightOk).symm
    subst weight
    have kept : (fun _ => (state.builderPendingPayments gloas).set
        (attestationPaymentPosition preset current data.slot)
        { (state.builderPendingPayments gloas)[
          attestationPaymentPosition preset current data.slot] with
          weight := (state.builderPendingPayments gloas)[
            attestationPaymentPosition preset current data.slot].weight } inside) =
        state.builderPendingPayments := by
      funext gloas'
      have same : gloas' = gloas := rfl
      subst same
      apply RootedVector.ext
      rw [RootedVector.elements_set]
      exact Vector.set_getElem_self inside
    simp only [kept]
  · rw [dite_eq_right inside] at computed
    cases computed

private theorem latestBlockSlotSearch_kept {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} (hSlot : after.slot = state.slot)
    (hRoots : after.blockRoots = state.blockRoots) (root : Root) :
    ∀ count (slot : EthLib.Consensus.Slot), slot.toNat = count →
      latestBlockSlotSearch after root slot = latestBlockSlotSearch state root slot := by
  intro count
  induction count using Nat.strong_induction_on with
  | _ count ih =>
    intro slot hCount
    conv =>
      lhs
      rw [latestBlockSlotSearch]
    conv =>
      rhs
      rw [latestBlockSlotSearch]
    rw [hSlot]
    by_cases inside : 0 < slot.toNat ∧
        state.slot.toNat < slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat
    · simp only [inside, getBlockRootAtSlot_congr hSlot hRoots]
      have hPrev : (slot - 1).toNat < count := by
        rw [← hCount, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
        simp
        omega
      rw [ih _ hPrev (slot - 1) rfl]
    · simp only [inside, ↓reduceDIte]

private theorem participationFlags_kept {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} (hSlot : after.slot = state.slot)
    (hRoots : after.blockRoots = state.blockRoots)
    (hCurrent : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint)
    (hPrevious : after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint)
    (hAvailability : after.executionPayloadAvailability = state.executionPayloadAvailability)
    (data : AttestationData) (delay : UInt64) (parentSlot : EthLib.Consensus.Slot) :
    getAttestationParticipationFlagIndices after data delay parentSlot =
      getAttestationParticipationFlagIndices state data delay parentSlot := by
  have hLatest (slot : EthLib.Consensus.Slot) :
      getLatestBlockSlot after slot parentSlot = getLatestBlockSlot state slot parentSlot := by
    unfold getLatestBlockSlot
    simp only [getBlockRootAtSlot_congr hSlot hRoots,
      latestBlockSlotSearch_kept hSlot hRoots _ _ _ rfl]
  have hPayload (gloas : .glamsterdam ≤ fork) :
      payloadMatches after gloas data parentSlot = payloadMatches state gloas data parentSlot := by
    unfold payloadMatches
    simp only [isAttestationSameSlot_congr hSlot hRoots, hLatest, hAvailability]
  have hRoot (epoch : Epoch) : getBlockRoot after epoch = getBlockRoot state epoch := by
    unfold getBlockRoot
    simp only [getBlockRootAtSlot_congr hSlot hRoots]
  unfold getAttestationParticipationFlagIndices
  by_cases hg : Fork.glamsterdam ≤ fork
  · simp only [getCurrentEpoch, hSlot, hCurrent, hPrevious, hg, ↓reduceDIte, hPayload,
      hRoot, getBlockRootAtSlot_congr hSlot hRoots]
    rfl
  · simp only [getCurrentEpoch, hSlot, hCurrent, hPrevious, hg, ↓reduceDIte,
      hRoot, getBlockRootAtSlot_congr hSlot hRoots]
    rfl

private theorem paymentReplay_accepts {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool}
    {participation : EpochParticipation preset fork} {attesters : List ValidatorIndex}
    (inside : attestationPaymentPosition preset current data.slot <
      (state.builderPendingPayments gloas).elements.size)
    {sameSlot : Bool} (same : isAttestationSameSlot state data = .ok sameSlot)
    (hFlags : ∀ index ∈ attesters, ∃ flags, participation.data[index.toNat]? = some flags) :
    recordPaymentWeight state gloas data current participation participation attesters = .ok state := by
  let payment := (state.builderPendingPayments gloas)[
    attestationPaymentPosition preset current data.slot]
  have noGain :
      attesters.foldlM (addPaymentWeight state participation participation) payment.weight =
        .ok payment.weight := by
    induction attesters with
    | nil => rfl
    | cons index rest ih =>
      obtain ⟨flags, found⟩ := hFlags index (by simp)
      have step : addPaymentWeight state participation participation payment.weight index =
          .ok payment.weight :=
        addPaymentWeight_eq_ok_iff.mpr ⟨flags, flags, found, found, by simp⟩
      rw [List.foldlM_cons, step]
      exact ih (fun i hi => hFlags i (List.mem_cons_of_mem _ hi))
  have existsOutput : ∃ after, recordPaymentWeight state gloas data current participation
      participation attesters = .ok after := by
    unfold recordPaymentWeight
    dsimp only
    rw [dite_eq_left inside]
    simp only [liftAccessor, same, Except.mapError, bind, Except.bind]
    by_cases weigh : sameSlot = true ∧ 0 < payment.withdrawal.amount
    · simp [payment, weigh, noGain, pure, Except.pure]
    · simp [payment, weigh, pure, Except.pure]
  obtain ⟨after, hAfter⟩ := existsOutput
  rw [paymentReplay_same hAfter] at hAfter
  exact hAfter

/-- A successful PQ attestation can be processed again with the same checks, configuration,
parent slot, and attestation. The second call succeeds and returns the first result unchanged. -/
theorem processAttestation_replay_pq {preset : Preset} {config : Config}
    {checks : SignatureChecks} {attestation : Attestation preset .pq}
    {state after : BeaconState preset .pq} {parentSlot : EthLib.Consensus.Slot}
    (first : processAttestation config checks state parentSlot attestation = .ok after) :
    processAttestation config checks after parentSlot attestation = .ok after := by
  have ha : Fork.altair ≤ .pq := by decide
  have hg : Fork.glamsterdam ≤ .pq := by decide
  rw [processAttestation_of_altair ha] at first ⊢
  obtain ⟨hChecks, earned, total, attesters, updated, numerator, proposer, raised,
    hEarned, _, hTotal, hAttesters, hFold, hProposer, hRaise, hPayment⟩ :=
    processAttestationAltair_eq_ok_iff.mp first
  rw [dite_eq_left hg] at hPayment
  let current := attestation.data.target.epoch == getCurrentEpoch state
  let flagged := setEpochParticipation state current updated
  have hFrame : after =
      { flagged with
        balances := raised.balances
        builderPendingPayments := after.builderPendingPayments } :=
    (recordPaymentWeight_eq hPayment).trans
      (congrArg (fun s : BeaconState preset .pq =>
        { s with builderPendingPayments := after.builderPendingPayments })
        (increaseBalance_frame hRaise))
  let modified (b : Bool) : BeaconState preset .pq :=
    { (setEpochParticipation state b updated) with
      balances := raised.balances
      builderPendingPayments := after.builderPendingPayments }
  have kept {α : Type} (f : BeaconState preset .pq → α)
      (h0 : f (modified false) = f state)
      (h1 : f (modified true) = f state) :
      f after = f state := by
    refine (congrArg f hFrame).trans ?_
    change f (modified current) = f state
    cases hC : current
    · exact h0
    · exact h1
  have hSlot := kept (·.slot) rfl rfl
  have earnedStable : getAttestationParticipationFlagIndices after attestation.data
        (after.slot - attestation.data.slot) parentSlot =
      getAttestationParticipationFlagIndices state attestation.data
        (state.slot - attestation.data.slot) parentSlot := by
    rw [hSlot]
    exact participationFlags_kept hSlot (kept (·.blockRoots) rfl rfl)
      (kept (·.currentJustifiedCheckpoint) rfl rfl)
      (kept (·.previousJustifiedCheckpoint) rfl rfl)
      (kept (·.executionPayloadAvailability) rfl rfl) _ _ _
  have attestersStable : getAttestingIndices config after attestation =
      getAttestingIndices config state attestation :=
    getAttestingIndices_eq_of_eq (kept (·.validators.data) rfl rfl)
      (kept (·.randaoMixes.elements) rfl rfl) attestation
  have hCurrent : getCurrentEpoch after = getCurrentEpoch state := by
    refine (congrArg getCurrentEpoch hFrame).trans ?_
    cases hC : current <;> simp [flagged, setEpochParticipation, hC, getCurrentEpoch]
  have hParticipation :
      (if current then after.currentEpochParticipation ha else after.previousEpochParticipation ha)
        = updated := by
    refine (congrArg (fun s : BeaconState preset .pq =>
      if current then s.currentEpochParticipation ha else s.previousEpochParticipation ha) hFrame).trans ?_
    cases hC : current <;> simp [flagged, setEpochParticipation, hC]
  have hSet : setEpochParticipation after current updated = after := by
    cases hC : current <;> simp [hC] at hParticipation
    · simp [setEpochParticipation, ← hParticipation]
    · simp [setEpochParticipation, ← hParticipation]
  have hTotalReplay : getTotalActiveBalance after = .ok total :=
    (kept getTotalActiveBalance rfl rfl).trans hTotal
  have hProposerReplay : getBeaconProposerIndex after = .ok proposer := by
    refine (kept getBeaconProposerIndex ?_ ?_).trans hProposer
    all_goals
      unfold modified getBeaconProposerIndex
      simp only [show Fork.fusaka ≤ .pq from by decide, ↓reduceDIte, setEpochParticipation,
        Bool.false_eq_true]
      rfl
  have hCommittees : checkAttestationCommittees config after attestation = .ok () :=
    (kept (fun s => checkAttestationCommittees config s attestation) rfl rfl).trans hChecks.2.2.2.2
  have hDeadline : checkInclusionDeadline after attestation.data.slot = .ok () :=
    (kept (fun s => checkInclusionDeadline s attestation.data.slot) rfl rfl).trans hChecks.2.2.2.1
  have hBalances : after.balances = raised.balances :=
    congrArg (·.balances) (recordPaymentWeight_eq hPayment)
  have hInside : proposer.toNat < after.balances.data.size := by
    rw [hBalances]
    obtain ⟨inside, _, hRaised⟩ := increaseBalance_eq_ok_iff.mp hRaise
    rw [hRaised]
    simpa [BeaconState.putBalance] using inside
  have hRaiseReplay : increaseBalance after proposer 0 = .ok after := by
    apply increaseBalance_eq_ok_iff.mpr
    refine ⟨hInside, ?_, ?_⟩
    · simpa using UInt64.toNat_lt_size after.balances.data[proposer.toNat]
    · simp [BeaconState.putBalance]
  apply processAttestationAltair_eq_ok_iff.mpr
  refine ⟨?_, earned, total, attesters, updated, 0, proposer, after,
    earnedStable.trans hEarned, (fun hf => False.elim (Nat.lt_irrefl _ hf)),
    hTotalReplay, attestersStable.trans hAttesters, ?_, hProposerReplay, ?_, ?_⟩
  · rw [show getPreviousEpoch after = getPreviousEpoch state by
      exact kept getPreviousEpoch rfl rfl, hCurrent, hSlot]
    exact ⟨hChecks.1, hChecks.2.1, hChecks.2.2.1, hDeadline, hCommittees⟩
  · rw [hCurrent]
    change attesters.foldlM (addAttesterFlags after total earned)
      ((if current then after.currentEpochParticipation ha else after.previousEpochParticipation ha),
        0) = .ok (updated, 0)
    rw [hParticipation]
    exact attestationFlagFold_replay total (getAttestingIndices_nodup hAttesters) hFold
  · rw [hCurrent]
    change increaseBalance (setEpochParticipation after current updated) proposer _ = .ok after
    rw [hSet]
    exact hRaiseReplay
  · rw [dite_eq_left hg, hCurrent]
    change recordPaymentWeight after hg attestation.data current
      (if current then after.currentEpochParticipation ha else after.previousEpochParticipation ha)
      updated attesters = .ok after
    rw [hParticipation]
    have hPaymentReplayed : ∃ sameSlot,
        isAttestationSameSlot after attestation.data = .ok sameSlot ∧
        attestationPaymentPosition preset current attestation.data.slot <
          (after.builderPendingPayments hg).elements.size := by
      have hFramePayment := recordPaymentWeight_eq hPayment
      unfold recordPaymentWeight at hPayment
      dsimp only at hPayment
      by_cases inside : attestationPaymentPosition preset current attestation.data.slot <
          (raised.builderPendingPayments hg).elements.size
      · rw [dite_eq_left inside] at hPayment
        obtain ⟨sameSlot, hSame, _⟩ := bind_ok_iff.mp hPayment
        have hSameAfter : isAttestationSameSlot after attestation.data =
            isAttestationSameSlot raised attestation.data := by
          apply isAttestationSameSlot_congr
          · exact congrArg (·.slot) hFramePayment
          · exact congrArg (·.blockRoots) hFramePayment
        exact ⟨sameSlot, hSameAfter.trans (liftAccessor_ok.mp hSame), by simpa using inside⟩
      · rw [dite_eq_right inside] at hPayment
        cases hPayment
    obtain ⟨sameSlot, hSame, hPaymentInside⟩ := hPaymentReplayed
    apply paymentReplay_accepts hPaymentInside hSame
    intro index hIndex
    obtain ⟨_, flags, _, hFlags, _⟩ :=
      foldlM_addAttesterFlags_hasFlag (getAttestingIndices_nodup hAttesters) hFold index hIndex
    exact ⟨flags, hFlags⟩

end EthLib.Consensus
