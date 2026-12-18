module

public import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Participation
import EthLib.Consensus.Proofs.Transition.AttestationAccepted
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: an attestation processed twice changes the state once

From Altair, an attestation that a state accepts is accepted again by the state it produces.

The second run, with the same configuration, signature checks and parent slot, returns that state.

Each attester already holds every flag it earns, so the proposer gains nothing.

From Gloas no attester is new, so the pending payment of the builder gains no weight.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

/-- Two states that give the same committees and shuffles agree on the size of some committees. -/
private theorem attestationCommitteesSize_of_eq {preset : Preset} {fork : Fork} {config : Config}
    {other state : BeaconState preset fork} {rulesFork : Fork} (data : AttestationData)
    (bits : Array Bool)
    -- The committee count of an epoch, checked, is the same.
    (checked : ∀ epoch, getCommitteeCountPerSlotChecked config other epoch rulesFork =
      getCommitteeCountPerSlotChecked config state epoch rulesFork)
    -- The committee count of an epoch is the same.
    (counted : ∀ epoch, getCommitteeCountPerSlot config other epoch rulesFork =
      getCommitteeCountPerSlot config state epoch rulesFork)
    -- The shuffle of an epoch is the same.
    (shuffled : ∀ epoch, attesterShuffle other epoch = attesterShuffle state epoch)
    -- Each committee is the same.
    (committees : ∀ slot index, getBeaconCommittee config other slot index rulesFork =
      getBeaconCommittee config state slot index rulesFork) :
    -- For any indices and offset, the two states give the same size.
    ∀ (indices : List CommitteeIndex) (offset : Nat),
      attestationCommitteesSize config other data bits rulesFork indices offset =
        attestationCommitteesSize config state data bits rulesFork indices offset := by
  intro indices
  induction indices with
  | nil => intro offset; rfl
  | cons index rest ih =>
    intro offset
    simp only [attestationCommitteesSize, checked, counted, shuffled, committees, ih]

/-- Adding earned flags that an attester already holds changes neither its flags nor the sum. -/
private theorem foldlM_addFlagReward_of_hasFlag {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) (total : Gwei) (earned : List UInt64)
    (index : ValidatorIndex) (flags : ParticipationFlags) (numerator : Gwei)
    (saturated : ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, flag.val.toUInt64 ∈ earned →
      hasFlag flags flag.val.toUInt64 = true) :
    ∀ fs : List (Fin PARTICIPATION_FLAG_WEIGHTS.length),
      fs.foldlM (addFlagReward state total earned index) (flags, numerator) =
        .ok (flags, numerator) := by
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

/-- An attester that holds every flag it earns keeps its flags and adds nothing to the sum. -/
private theorem addAttesterFlags_of_hasFlag {preset : Preset} {fork : Fork}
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
  rw [dite_eq_left inside, hFlags', foldlM_addFlagReward_of_hasFlag state total earned index flags
    numerator saturated]
  simp only [bind, Except.bind, pure, Except.pure, ← hFlags', Array.set_getElem_self]

/-- Folding the flags of distinct attesters again over the output of a fold changes nothing.

The second fold may read any state and total balance, and keeps its starting numerator. -/
theorem foldlM_addAttesterFlags_replay {preset : Preset} {fork : Fork}
    {state replayState : BeaconState preset fork} {total : Gwei} (replayTotal : Gwei)
    {earned : List UInt64} {attesters : List ValidatorIndex}
    {before after : EpochParticipation preset fork} {numerator gain replayNumerator : Gwei}
    (distinct : (attesters.map UInt64.toNat).Nodup)
    (first : attesters.foldlM (addAttesterFlags state total earned) (before, numerator) =
      .ok (after, gain)) :
    attesters.foldlM (addAttesterFlags replayState replayTotal earned) (after, replayNumerator) =
      .ok (after, replayNumerator) := by
  -- After the first fold, each attester holds every flag it earns.
  have step : ∀ index ∈ attesters,
      addAttesterFlags replayState replayTotal earned (after, replayNumerator) index =
        .ok (after, replayNumerator) := by
    intro index hm
    obtain ⟨_, flags, _, hAfter, hFlag⟩ := foldlM_addAttesterFlags_hasFlag distinct first index hm
    apply addAttesterFlags_of_hasFlag replayState replayTotal earned after replayNumerator index
      flags hAfter
    intro flag hf
    simp [hFlag flag, hf]
  clear first distinct
  induction attesters with
  | nil => rfl
  | cons index rest ih =>
    rw [List.foldlM_cons, step index (by simp)]
    exact ih (fun i hi => step i (List.mem_cons_of_mem _ hi))

/-- From Gloas, a payment weighed with the same flags before and after returns the state.

The vote must read its own slot, the payment must be in the vector, and each attester must exist. -/
private theorem recordPaymentWeight_same_ok {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool}
    {participation : EpochParticipation preset fork} {attesters : List ValidatorIndex}
    {sameSlot : Bool} (same : isAttestationSameSlot state data = .ok sameSlot)
    (position : attestationPaymentPosition preset current data.slot <
      2 * preset.SLOTS_PER_EPOCH.toNat)
    (inside : ∀ attester ∈ attesters, attester.toNat < participation.data.size ∧
      attester.toNat < state.validators.data.size) :
    recordPaymentWeight state gloas data current participation participation attesters =
      .ok state := by
  -- With the same flags before and after, no attester adds to the weight, so the sum fits.
  obtain ⟨after, computed⟩ := recordPaymentWeight_exists (before := participation)
    (updated := participation) (attesters := attesters) same position
    (fun attester member => ⟨(inside attester member).1, (inside attester member).1,
      (inside attester member).2⟩)
    (by simpa [List.map_const'] using UInt64.toNat_lt_size _)
  rw [recordPaymentWeight_of_same computed] at computed
  exact computed

/-- From Altair, the state that an attestation produces accepts it again and returns itself.

The configuration, the signature checks and the parent slot are the same both times. -/
theorem processAttestation_replay {preset : Preset} {fork : Fork} {config : Config}
    {checks : SignatureChecks} {attestation : Attestation preset fork}
    {state after : BeaconState preset fork} {parentSlot : Slot}
    (altair : .altair ≤ fork)
    (first : processAttestation config checks state parentSlot attestation = .ok after) :
    processAttestation config checks after parentSlot attestation = .ok after := by
  rw [processAttestation_of_altair altair] at first ⊢
  obtain ⟨hChecks, earned, total, attesters, updated, numerator, proposer, raised,
    hEarned, hSigned, hTotal, hAttesters, hFold, hProposer, hRaise, hLast⟩ :=
    processAttestationAltair_eq_ok_iff.mp first
  let current := attestation.data.target.epoch == getCurrentEpoch state
  -- After the proposer reward, only the pending payments of the builders change.
  have hWrites :
      after = { raised with builderPendingPayments := after.builderPendingPayments } := by
    split at hLast
    · exact recordPaymentWeight_eq hLast
    · subst hLast
      rfl
  -- The first run writes one list of flags, the balances and the pending payments.
  have hFrame : after =
      { setEpochParticipation state current updated with
        balances := raised.balances
        builderPendingPayments := after.builderPendingPayments } :=
    hWrites.trans (congrArg (fun s : BeaconState preset fork =>
        { s with builderPendingPayments := after.builderPendingPayments })
      (increaseBalance_frame hRaise))
  let modified (b : Bool) : BeaconState preset fork :=
    { (setEpochParticipation state b updated) with
      balances := raised.balances
      builderPendingPayments := after.builderPendingPayments }
  -- A read of none of those fields gives the same value on both states.
  have kept {α : Type} (f : BeaconState preset fork → α)
      (h0 : f (modified false) = f state)
      (h1 : f (modified true) = f state) :
      f after = f state := by
    refine (congrArg f hFrame).trans ?_
    change f (modified current) = f state
    cases hC : current
    · exact h0
    · exact h1
  -- The committees of the attestation read the registry and the mixes, which none of them changes.
  have committeesKept (b : Bool) :
      checkAttestationCommittees config (modified b) attestation =
        checkAttestationCommittees config state attestation := by
    unfold checkAttestationCommittees
    simp only [attestationCommitteesSize_of_eq (config := config) (rulesFork := fork)
      (other := modified b) (state := state)
      attestation.data attestation.aggregationBits.bits
      (fun _ => by unfold getCommitteeCountPerSlotChecked; cases b <;> rfl)
      (fun _ => by unfold getCommitteeCountPerSlot; cases b <;> rfl)
      (fun _ => by unfold attesterShuffle; cases b <;> rfl)
      (fun _ _ => by unfold getBeaconCommittee; cases b <;> rfl)]
    have checked : getCommitteeCountPerSlotChecked config (modified b)
        attestation.data.target.epoch = getCommitteeCountPerSlotChecked config state
        attestation.data.target.epoch := by
      unfold getCommitteeCountPerSlotChecked; cases b <;> rfl
    have committee : getBeaconCommittee config (modified b) attestation.data.slot
        attestation.data.index = getBeaconCommittee config state attestation.data.slot
        attestation.data.index := by
      unfold getBeaconCommittee; cases b <;> rfl
    rw [checked, committee]
  have hSlot := kept (·.slot) rfl rfl
  have hRoots := kept (·.blockRoots) rfl rfl
  have hValidators := kept (·.validators) rfl rfl
  have earnedStable : getAttestationParticipationFlagIndices after attestation.data
        (after.slot - attestation.data.slot) parentSlot =
      getAttestationParticipationFlagIndices state attestation.data
        (state.slot - attestation.data.slot) parentSlot := by
    rw [hSlot]
    exact getAttestationParticipationFlagIndices_congr hSlot hRoots
      (kept (·.currentJustifiedCheckpoint) rfl rfl)
      (kept (·.previousJustifiedCheckpoint) rfl rfl)
      (fun gloas => kept (·.executionPayloadAvailability gloas) rfl rfl) _ _ _
  have attestersStable : getAttestingIndices config after attestation =
      getAttestingIndices config state attestation :=
    getAttestingIndices_eq_of_eq (kept (·.validators.data) rfl rfl)
      (kept (·.randaoMixes.elements) rfl rfl) attestation
  have hCurrent : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, hSlot]
  -- The flags of the target epoch after the first run are the flags that its fold returned.
  have hParticipation : recentParticipation after altair current = updated := by
    refine (congrArg (fun s : BeaconState preset fork => recentParticipation s altair current)
      hFrame).trans ?_
    cases hC : current <;> simp [recentParticipation, setEpochParticipation]
  have hSet : setEpochParticipation after current updated = after := by
    cases hC : current <;> simp [recentParticipation, hC] at hParticipation
    · simp [setEpochParticipation, ← hParticipation]
    · simp [setEpochParticipation, ← hParticipation]
  have hTotalReplay : getTotalActiveBalance after = .ok total :=
    (kept getTotalActiveBalance rfl rfl).trans hTotal
  have hProposerReplay : getBeaconProposerIndex after = .ok proposer := by
    refine (getBeaconProposerIndex_congr hSlot (kept (·.randaoMixes) rfl rfl)
      (fun fulu => kept (·.proposerLookahead fulu) rfl rfl)
      (kept (fun s => getActiveValidatorIndicesChecked s (getCurrentEpoch state)) rfl rfl)
      (fun _ _ => by rw [hValidators])).trans hProposer
  have hCommittees : checkAttestationCommittees config after attestation = .ok () :=
    (kept (fun s => checkAttestationCommittees config s attestation)
      (committeesKept false) (committeesKept true)).trans hChecks.2.2.2.2
  have hDeadline : checkInclusionDeadline after attestation.data.slot = .ok () :=
    (kept (fun s => checkInclusionDeadline s attestation.data.slot) rfl rfl).trans hChecks.2.2.2.1
  -- The proposer earns nothing the second time, so its balance stays as it is.
  have hRaiseReplay : increaseBalance after proposer 0 = .ok after := by
    have hBalances : after.balances = raised.balances := congrArg (·.balances) hWrites
    obtain ⟨inside, _, hRaised⟩ := increaseBalance_eq_ok_iff.mp hRaise
    have hInside : proposer.toNat < after.balances.data.size := by
      rw [hBalances, hRaised]
      simpa [BeaconState.putBalance] using inside
    apply increaseBalance_eq_ok_iff.mpr
    refine ⟨hInside, ?_, ?_⟩
    · simpa using UInt64.toNat_lt_size after.balances.data[proposer.toNat]
    · simp [BeaconState.putBalance]
  apply processAttestationAltair_eq_ok_iff.mpr
  refine ⟨?_, earned, total, attesters, updated, 0, proposer, after,
    earnedStable.trans hEarned, ?_, hTotalReplay, attestersStable.trans hAttesters, ?_,
    hProposerReplay, ?_, ?_⟩
  · rw [show getPreviousEpoch after = getPreviousEpoch state by
      exact kept getPreviousEpoch rfl rfl, hCurrent, hSlot]
    exact ⟨hChecks.1, hChecks.2.1, hChecks.2.2.1, hDeadline, hCommittees⟩
  -- Before PQ the signature check reads the committees and the keys, which the run keeps.
  · intro before
    obtain ⟨indexed, hIndexed, hValid⟩ := hSigned before
    refine ⟨indexed, ?_, ?_⟩
    · simpa only [getIndexedAttestation, attestersStable] using hIndexed
    · exact (kept (fun s => isValidIndexedAttestation config checks s indexed) rfl rfl).trans
        hValid
  · rw [hCurrent]
    change attesters.foldlM (addAttesterFlags after total earned)
      (recentParticipation after altair current, 0) = .ok (updated, 0)
    rw [hParticipation]
    exact foldlM_addAttesterFlags_replay total (getAttestingIndices_nodup hAttesters) hFold
  · rw [hCurrent]
    change increaseBalance (setEpochParticipation after current updated) proposer _ = .ok after
    rw [hSet]
    exact hRaiseReplay
  -- From Gloas the payment is weighed with the flags of the first run on both sides.
  · split
    · rename_i gloas
      rw [dite_eq_left gloas] at hLast
      rw [hCurrent]
      change recordPaymentWeight after gloas attestation.data current
        (recentParticipation after altair current) updated attesters = .ok after
      rw [hParticipation]
      obtain ⟨sameSlot, hSame⟩ := recordPaymentWeight_sameSlot hLast
      have hSameAfter : isAttestationSameSlot after attestation.data = .ok sameSlot :=
        (isAttestationSameSlot_congr (congrArg (·.slot) hWrites)
          (congrArg (·.blockRoots) hWrites) _).trans hSame
      apply recordPaymentWeight_same_ok hSameAfter
        (by simpa using attestationPaymentPosition_lt_of_recordPaymentWeight hLast)
      intro attester member
      obtain ⟨_, flags, _, hFlags, _⟩ :=
        foldlM_addAttesterFlags_hasFlag (getAttestingIndices_nodup hAttesters) hFold attester
          member
      exact ⟨(Array.getElem?_eq_some_iff.mp hFlags).1,
        lt_size_of_getAttestingIndices (attestersStable.trans hAttesters) attester member⟩
    · rfl

end EthLib.Consensus
