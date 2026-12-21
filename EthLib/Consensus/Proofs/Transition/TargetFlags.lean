module

public import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Proofs: where a timely target flag comes from, in one attestation

Justification adds the stake of the unslashed validators whose byte holds the timely target flag.

An attestation sets that flag only for its attesters, and only for a vote of the right link.

This is the step of one attestation toward the invariant that justification counts only such votes.

Gasper §4.4, Definition 4.5, justifies a checkpoint by the stake of the votes for one link.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From Altair: the flags of the current epoch when asked for it, else of the previous epoch.

From Altair the state keeps one byte of flags for each validator, in each of these two epochs. -/
def recentParticipation (state : BeaconState preset fork) (altair : .altair ≤ fork)
    (current : Bool) : EpochParticipation preset fork :=
  if current then state.currentEpochParticipation altair
  else state.previousEpochParticipation altair

/-- From Altair: the byte at a position of a list of flags holds the timely target flag. -/
def TargetFlagAt (participation : EpochParticipation preset fork) (position : Nat) : Prop :=
  ∃ flags, participation.data[position]? = some flags ∧
    hasFlag flags TIMELY_TARGET_FLAG_INDEX = true

/-- Setting a flag other than the target flag never sets the target flag. -/
private theorem hasFlag_addFlag_target (flags : ParticipationFlags) (flag : Fin 3)
    (set : hasFlag (addFlag flags flag.val.toUInt64) TIMELY_TARGET_FLAG_INDEX = true) :
    hasFlag flags TIMELY_TARGET_FLAG_INDEX = true ∨
      flag.val.toUInt64 = TIMELY_TARGET_FLAG_INDEX := by
  have other : ∀ bit : ParticipationFlags, bit &&& flagBit TIMELY_TARGET_FLAG_INDEX = 0 →
      hasFlag (flags ||| bit) TIMELY_TARGET_FLAG_INDEX =
        hasFlag flags TIMELY_TARGET_FLAG_INDEX := by
    intro bit clear
    have cleared := congrArg UInt8.toBitVec clear
    simp only [hasFlag]
    congr 1
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or] at cleared ⊢
    rw [BitVec.and_or_distrib_right, cleared]
    simp
  match flag with
  | ⟨1, _⟩ => exact .inr rfl
  | ⟨0, _⟩ => exact .inl (by rw [← other (flagBit (0 : Nat).toUInt64) (by decide)]; exact set)
  | ⟨2, _⟩ => exact .inl (by rw [← other (flagBit (2 : Nat).toUInt64) (by decide)]; exact set)

/-- The earned flags read a root of the target epoch, and hold the target flag for it on time. -/
private theorem getAttestationParticipationFlagIndices_targetMem {data : AttestationData}
    {inclusionDelay : UInt64} {parentSlot : Slot} {earned : List UInt64}
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok earned) :
    ∃ root, getBlockRoot state data.target.epoch = .ok root ∧
      (TIMELY_TARGET_FLAG_INDEX ∈ earned ↔
        data.target.root = root ∧ (.dencun ≤ fork ∨ inclusionDelay ≤ preset.SLOTS_PER_EPOCH)) := by
  unfold getAttestationParticipationFlagIndices at computed
  simp only [bind_ok_iff] at computed
  generalize (if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
    else state.previousJustifiedCheckpoint) = justified at computed
  obtain ⟨root, rootOk, _, _, _, _, final⟩ := computed
  refine ⟨root, rootOk, ?_⟩
  split at final
  · rename_i matching
    simp only [pure, Except.pure, Except.ok.injEq] at final
    subst final
    simp [TIMELY_SOURCE_FLAG_INDEX, TIMELY_TARGET_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX, matching]
  · cases final

/-- Earned flags hold the target flag only if the vote names the root of its target epoch. -/
theorem getAttestationParticipationFlagIndices_targetRoot {data : AttestationData}
    {inclusionDelay : UInt64} {parentSlot : Slot} {earned : List UInt64}
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok earned)
    (target : TIMELY_TARGET_FLAG_INDEX ∈ earned) :
    getBlockRoot state data.target.epoch = .ok data.target.root := by
  obtain ⟨root, rootOk, decided⟩ := getAttestationParticipationFlagIndices_targetMem computed
  rw [rootOk, (decided.mp target).1]

/-- The read of the earned flags reads a root of the target epoch. -/
theorem getAttestationParticipationFlagIndices_rootOk {data : AttestationData}
    {inclusionDelay : UInt64} {parentSlot : Slot} {earned : List UInt64}
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok earned) :
    ∃ root, getBlockRoot state data.target.epoch = .ok root :=
  (getAttestationParticipationFlagIndices_targetMem computed).imp fun _ read => read.1

/-- On time, the earned flags hold the target flag exactly when the vote names the target root. -/
theorem getAttestationParticipationFlagIndices_target_iff {data : AttestationData}
    {inclusionDelay : UInt64} {parentSlot : Slot} {earned : List UInt64}
    -- The read of the earned flags succeeds.
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok earned)
    -- Before Deneb the delay is at most one epoch.
    (timely : fork < .dencun → inclusionDelay ≤ preset.SLOTS_PER_EPOCH) :
    -- The target flag is earned exactly when the state reads the target root for its epoch.
    TIMELY_TARGET_FLAG_INDEX ∈ earned ↔
      getBlockRoot state data.target.epoch = .ok data.target.root := by
  obtain ⟨root, rootOk, decided⟩ := getAttestationParticipationFlagIndices_targetMem computed
  have onTime : .dencun ≤ fork ∨ inclusionDelay ≤ preset.SLOTS_PER_EPOCH := by
    by_cases dencun : .dencun ≤ fork
    · exact .inl dencun
    · exact .inr (timely (Nat.lt_of_not_le dencun))
  rw [decided, rootOk, Except.ok.injEq]
  exact ⟨fun ⟨same, _⟩ => same.symm, fun same => ⟨same.symm, onTime⟩⟩

/-- From Altair, an active, unslashed validator with the current target flag participates. -/
theorem mem_getUnslashedParticipatingIndices_of_currentTargetFlag {fork : Fork}
    {state : BeaconState preset fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    {indices : List ValidatorIndex}
    -- The read of the participants with the target flag in the current epoch succeeds.
    (computed : getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
      (getCurrentEpoch state) = .ok indices)
    {index : ValidatorIndex}
    -- The validator is active in the current epoch.
    (active : index ∈ getActiveValidatorIndices state (getCurrentEpoch state))
    -- It is not slashed.
    (unslashed : (state.validators.data[index.toNat]?).map (·.slashed) = some false)
    -- It holds the target flag of the current epoch.
    (flagged : TargetFlagAt (state.currentEpochParticipation altair) index.toNat) :
    -- It is among the participants.
    index ∈ indices := by
  obtain ⟨validator, found, clean⟩ := Option.map_eq_some_iff.mp unslashed
  obtain ⟨flags, read, set⟩ := flagged
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  rw [ite_eq_left (Or.inr rfl)] at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨activeIndices, checked, entries, entriesOk, rfl⟩ := computed
  have member : index ∈ activeIndices :=
    (getActiveValidatorIndicesChecked_ok checked).symm ▸ active
  obtain ⟨entry, listed, step⟩ := exists_mem_of_mapM_ok entriesOk member
  simp only [ite_true, read] at step
  -- The read succeeds, so the flag index is below 8.
  --
  -- The flags are one byte: Altair beacon chain specification, §Types.
  split at step
  · cases step
  simp only [getValidator_eq_ok_iff.mpr found, bind, Except.bind, Except.ok.injEq] at step
  subst step
  simp only [List.mem_map, List.mem_filter]
  exact ⟨_, ⟨listed, by simp [set, clean]⟩, rfl⟩

/-- One flag of one attester sets the target flag only if it was set or the step earns it. -/
private theorem addFlagReward_target {total : Gwei} {earned : List UInt64}
    {index : ValidatorIndex} {flags flags' : ParticipationFlags} {numerator numerator' : Gwei}
    {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    (computed :
      addFlagReward state total earned index (flags, numerator) flag = .ok (flags', numerator'))
    (set : hasFlag flags' TIMELY_TARGET_FLAG_INDEX = true) :
    hasFlag flags TIMELY_TARGET_FLAG_INDEX = true ∨ TIMELY_TARGET_FLAG_INDEX ∈ earned := by
  unfold addFlagReward at computed
  dsimp only at computed
  split at computed
  · rename_i chosen
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := computed
    rcases hasFlag_addFlag_target flags flag set with old | same
    · exact .inl old
    · exact .inr (same ▸ chosen.1)
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, _⟩ := computed
    exact .inl set

/-- One attester keeps the size, and sets the target flag only at its own position if earned. -/
private theorem addAttesterFlags_target {total : Gwei} {earned : List UInt64}
    -- A validator index, the flags before and after, and the numerators before and after.
    {index : ValidatorIndex} {participation updated : EpochParticipation preset fork}
    {numerator numerator' : Gwei}
    -- The attester step takes `participation` and `numerator` to `updated` and `numerator'`.
    (computed :
      addAttesterFlags state total earned (participation, numerator) index =
        .ok (updated, numerator')) :
    -- The list of flags keeps its size.
    updated.data.size = participation.data.size ∧
      -- A position with the target flag after had it before, or else these two facts hold.
      ∀ position, TargetFlagAt updated position →
        TargetFlagAt participation position ∨
          -- The earned flags hold the target flag.
          TIMELY_TARGET_FLAG_INDEX ∈ earned ∧
          -- The position is that of the index.
          index.toNat = position := by
  unfold addAttesterFlags at computed
  dsimp only at computed
  split at computed
  · rename_i inside
    simp only [bind_ok_iff] at computed
    obtain ⟨⟨flags, _⟩, fold, final⟩ := computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at final
    obtain ⟨rfl, _⟩ := final
    have byte : hasFlag flags TIMELY_TARGET_FLAG_INDEX = true →
        hasFlag participation.data[index.toNat] TIMELY_TARGET_FLAG_INDEX = true ∨
          TIMELY_TARGET_FLAG_INDEX ∈ earned :=
      foldlM_ok_invariant
        (fun step => hasFlag step.1 TIMELY_TARGET_FLAG_INDEX = true →
          hasFlag participation.data[index.toNat] TIMELY_TARGET_FLAG_INDEX = true ∨
            TIMELY_TARGET_FLAG_INDEX ∈ earned)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ holds step set =>
          (addFlagReward_target step set).elim holds .inr)
        .inl fold
    refine ⟨by simp, fun position ⟨value, found, set⟩ => ?_⟩
    rw [Array.getElem?_set] at found
    split at found
    · rename_i same
      cases found
      rcases byte set with old | chosen
      · exact .inl ⟨_, by rw [← same]; exact Array.getElem?_eq_getElem inside, old⟩
      · exact .inr ⟨chosen, same⟩
    · exact .inl ⟨value, found, set⟩
  · cases computed

/-- Adding flags of the three kinds sets the target flag only if it was set or is among them. -/
theorem hasFlag_foldl_addFlag_target :
    ∀ (flags : List UInt64) (old : ParticipationFlags),
      flags.Sublist [TIMELY_SOURCE_FLAG_INDEX, TIMELY_TARGET_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX] →
      hasFlag (flags.foldl addFlag old) TIMELY_TARGET_FLAG_INDEX = true →
      hasFlag old TIMELY_TARGET_FLAG_INDEX = true ∨ TIMELY_TARGET_FLAG_INDEX ∈ flags
  | [], _, _, set => .inl set
  | flag :: rest, old, kinds, set => by
    have known : flag ∈ [TIMELY_SOURCE_FLAG_INDEX, TIMELY_TARGET_FLAG_INDEX,
        TIMELY_HEAD_FLAG_INDEX] := kinds.subset List.mem_cons_self
    rcases hasFlag_foldl_addFlag_target rest (addFlag old flag)
        ((List.sublist_cons_self flag rest).trans kinds) set with middle | later
    · simp only [TIMELY_SOURCE_FLAG_INDEX, TIMELY_TARGET_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX,
        List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl
      · exact (hasFlag_addFlag_target old ⟨0, by decide⟩ middle).imp id (absurd · (by decide))
      · exact .inr List.mem_cons_self
      · exact (hasFlag_addFlag_target old ⟨2, by decide⟩ middle).imp id (absurd · (by decide))
    · exact .inr (List.mem_cons_of_mem flag later)

/-- A fold whose steps each set a target flag only at the position of their index, if earned. -/
theorem foldlM_targetFlag {σ : Type} {earned : Prop} {flagsOf : σ → EpochParticipation preset fork}
    -- A step that carries the flags, read by the projection `flagsOf`, and more.
    {step : σ → ValidatorIndex → Except TransitionError σ}
    -- A flag after a step was there before, or `earned` holds and the flag is at the index.
    (each : ∀ carried index updated, step carried index = .ok updated →
      ∀ position, TargetFlagAt (flagsOf updated) position →
        TargetFlagAt (flagsOf carried) position ∨ earned ∧ index.toNat = position) :
    -- For indices, the fold takes `start` to `finish`, and a position has the flag after it.
    ∀ (indices : List ValidatorIndex) (start finish : σ),
      indices.foldlM step start = .ok finish → ∀ position, TargetFlagAt (flagsOf finish) position →
        -- The flag was there before, or else these two facts hold.
        TargetFlagAt (flagsOf start) position ∨
          -- The condition `earned` holds.
          earned ∧
          -- The position is that of an index of the list.
          ∃ index ∈ indices, index.toNat = position
  | [], start, finish, computed, position, flagged => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact .inl flagged
  | first :: rest, start, finish, computed, position, flagged => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, middleOk, computed⟩ := computed
    rcases foldlM_targetFlag each rest middle finish computed position flagged with
      old | ⟨chosen, index, member, place⟩
    · rcases each start first middle middleOk position old with older | ⟨chosen, place⟩
      · exact .inl older
      · exact .inr ⟨chosen, first, List.mem_cons_self, place⟩
    · exact .inr ⟨chosen, index, List.mem_cons_of_mem first member, place⟩

/-- From Altair, setting the flags of attesters keeps the size of the list of flags. -/
theorem foldlM_addAttesterFlags_target {total : Gwei} {earned : List UInt64}
    -- The attesters, the flags before and after, and the numerators before and after.
    {attesters : List ValidatorIndex} {participation updated : EpochParticipation preset fork}
    {numerator numerator' : Gwei}
    -- The attester steps take `participation` and `numerator` to `updated` and `numerator'`.
    (computed : attesters.foldlM (addAttesterFlags state total earned) (participation, numerator) =
      .ok (updated, numerator')) :
    -- The list of flags keeps its size.
    updated.data.size = participation.data.size ∧
      -- A position gains the timely target flag only if these two facts hold.
      ∀ position, TargetFlagAt updated position →
        TargetFlagAt participation position ∨
          -- The earned flags hold the target flag.
          TIMELY_TARGET_FLAG_INDEX ∈ earned ∧
            -- The position is that of one of the attesters.
            ∃ attester ∈ attesters, attester.toNat = position := by
  refine ⟨foldlM_ok_rel (fun a b : EpochParticipation preset fork × Gwei =>
      b.1.data.size = a.1.data.size) (fun _ => rfl) (fun one two => two.trans one)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ ok => (addAttesterFlags_target ok).1) computed,
    fun position flagged => ?_⟩
  exact foldlM_targetFlag (flagsOf := Prod.fst)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ ok => (addAttesterFlags_target ok).2) attesters _ _ computed position
    flagged

/-- From Altair, a target flag that an attestation sets comes from a vote that passed the checks. -/
theorem processAttestationAltair_targetFlag {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {parentSlot : Slot}
    -- The attestation step succeeds with the state `after`.
    (computed :
      processAttestationAltair config checks state attestation altair parentSlot = .ok after)
    -- The boolean `current` selects the current epoch when true, else the previous one.
    (current : Bool) (position : Nat)
    -- The flag is at a position of the flags of the current epoch, or else of the previous one.
    (flagged : TargetFlagAt (recentParticipation after altair current) position) :
    -- Either the target flag was already at that position of the same epoch before the step.
    TargetFlagAt (recentParticipation state altair current) position ∨
      -- Then six facts hold.
      -- The attesters of the attestation exist.
      ∃ attesters, getAttestingIndices config state attestation = .ok attesters ∧
        -- Before PQ its indexed form passes the signature checks of the step.
        -- That form lists the attesters, and holds the data of the attestation.
        (∀ before : fork < .pq, ∃ indexed,
          -- Or the attestation set it, and its indexed attestation exists.
          getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
          -- Its aggregate signature passes the checks of the step, under the keys of its attesters.
          isValidIndexedAttestation config checks state indexed = .ok true ∧
          -- It holds an attester at that position.
          indexed.attestingIndices.data.toList = attesters ∧ indexed.data = attestation.data) ∧
        -- One attester is at that position.
        (∃ attester ∈ attesters, attester.toNat = position) ∧
        -- The target epoch is the epoch of those flags.
        attestation.data.target.epoch =
          (if current then getCurrentEpoch state else getPreviousEpoch state) ∧
        -- The source is the justified checkpoint that the state holds for that epoch.
        attestation.data.source =
          (if current then state.currentJustifiedCheckpoint
          else state.previousJustifiedCheckpoint) ∧
        -- The target root is the root of the block at the first slot of that epoch.
        getBlockRoot state attestation.data.target.epoch = .ok attestation.data.target.root := by
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have kept : recentParticipation run.result altair current =
      recentParticipation run.raised altair current := by
    rw [run.result_writes]
    rfl
  -- The state after the proposer reward is the state with the new flags and one balance set.
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  rw [raised] at kept
  simp only [BeaconState.putBalance, recentParticipation] at kept
  unfold recentParticipation at flagged
  rw [kept] at flagged
  -- Before PQ the indexed form that the step checks lists the attesters, with the data.
  have checkedForm : ∀ before : fork < .pq, ∃ indexed,
      getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
      isValidIndexedAttestation config checks state indexed = .ok true ∧
      indexed.attestingIndices.data.toList = run.attesters ∧ indexed.data = attestation.data := by
    intro before
    obtain ⟨indexed, indexedOk, valid⟩ := run.signedOk before
    obtain ⟨indexed', made, listed, dataEq, -⟩ :=
      getIndexedAttestation_of_getAttestingIndices (.absent before) run.attestersOk
    obtain rfl := Except.ok.inj (made.symm.trans indexedOk)
    exact ⟨indexed', made, valid, by rw [listed, List.toList_toArray], dataEq⟩
  obtain ⟨source, -⟩ := getAttestationParticipationFlagIndices_spec run.earnedOk
  -- The fold is generalized over the epoch of its flags, so it is named here.
  have fold := run.foldedOk
  generalize chosen : (attestation.data.target.epoch == getCurrentEpoch state) = same
    at fold flagged
  have moved := (foldlM_addAttesterFlags_target fold).2 position
  cases same <;> cases current
  · rcases moved (by simpa [setEpochParticipation] using flagged) with
      old | ⟨target, attester, member, place⟩
    · exact .inl (by simpa [recentParticipation] using old)
    have root := getAttestationParticipationFlagIndices_targetRoot run.earnedOk target
    have other : attestation.data.target.epoch ≠ getCurrentEpoch state := ne_of_beq_false chosen
    refine .inr ⟨run.attesters, run.attestersOk, checkedForm, ⟨attester, member, place⟩,
      run.recentOk.resolve_right other, ?_, root⟩
    simpa [other] using source
  · exact .inl (by simpa [setEpochParticipation, recentParticipation] using flagged)
  · exact .inl (by simpa [setEpochParticipation, recentParticipation] using flagged)
  · rcases moved (by simpa [setEpochParticipation] using flagged) with
      old | ⟨target, attester, member, place⟩
    · exact .inl (by simpa [recentParticipation] using old)
    have root := getAttestationParticipationFlagIndices_targetRoot run.earnedOk target
    have here : attestation.data.target.epoch = getCurrentEpoch state := beq_iff_eq.mp chosen
    refine .inr ⟨run.attesters, run.attestersOk, checkedForm, ⟨attester, member, place⟩,
      here, ?_, root⟩
    simpa [here] using source

end EthLib.Consensus
