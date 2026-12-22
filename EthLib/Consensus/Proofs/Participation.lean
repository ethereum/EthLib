module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Participation
public import EthLib.Consensus.Proofs.Accessors

/-!
# Proofs: participation flags

A validator with a participation flag is active and not slashed, and its flag is set.

The other theorems give the flags an attestation earns, when a vote matches, and the base reward.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- A flag that is added is set, at any index. -/
theorem hasFlag_addFlag (flags : ParticipationFlags) (flagIndex : UInt64) :
    hasFlag (addFlag flags flagIndex) flagIndex = true := by
  simp only [hasFlag, addFlag, beq_iff_eq]
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or]
  ext k
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases (flagBit flagIndex).toBitVec[k] <;> simp

/-- A validator that participates with a flag in a recent epoch is active then and not slashed. -/
theorem mem_getUnslashedParticipatingIndices {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {flagIndex : UInt64} {epoch : Epoch} {result : List ValidatorIndex}
    -- The unslashed validators with the flag in the epoch are `result`.
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok result) :
    -- Each of them is active in the epoch.
    ∀ index ∈ result, index ∈ getActiveValidatorIndices state epoch ∧
      -- The registry holds a validator at the index.
      (∃ validator, getValidator state index = .ok validator ∧
        -- That validator is not slashed.
        validator.slashed = false) ∧
      -- The participation of the epoch, current or previous, holds a byte `flags` at the index.
      ∃ flags,
        (if epoch = getCurrentEpoch state then (state.currentEpochParticipation altair).data
          else (state.previousEpochParticipation altair).data)[index.toNat]? = some flags ∧
        -- The flag is set in that byte.
        hasFlag flags flagIndex = true := by
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨activeIndices, checked, read, readOk, rfl⟩ := computed
    obtain rfl := getActiveValidatorIndicesChecked_ok checked
    intro index member
    simp only [List.mem_map, List.mem_filter] at member
    obtain ⟨⟨same, kept⟩, ⟨found, keptTrue⟩, rfl⟩ := member
    obtain ⟨candidate, active, step⟩ := mapM_ok_mem readOk _ found
    split at step
    · rename_i flags read
      split at step
      · cases step
      simp only [bind_ok_iff, Except.ok.injEq, Prod.mk.injEq] at step
      obtain ⟨validator, validatorOk, rfl, rfl⟩ := step
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at keptTrue
      exact ⟨active, ⟨validator, validatorOk, keptTrue.2⟩, flags, read, keptTrue.1⟩
    · cases step
  · cases computed

/-- A list of participants of a recent epoch exists only when the active indices of that epoch do.

The checked read of the active indices then succeeds and returns them. -/
theorem getActiveValidatorIndicesChecked_of_getUnslashedParticipatingIndices
    {state : BeaconState preset fork} {altair : .altair ≤ fork} {flagIndex : UInt64}
    {epoch : Epoch} {result : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok result) :
    getActiveValidatorIndicesChecked state epoch = .ok (getActiveValidatorIndices state epoch) := by
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨activeIndices, checked, -⟩ := computed
    rw [checked, getActiveValidatorIndicesChecked_ok checked]
  · cases computed

/-- The index of each flag that has a weight is below 8.

The Altair beacon chain specification sets the indices 0 to 2, §Participation flag indices. -/
theorem flagIndex_lt_eight (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    flag.val.toUInt64 < 8 := by
  revert flag
  decide

/-- At a flag index of 8 or more, a lookup succeeds only when no validator is active.

The Altair beacon chain specification makes the flags one byte, §Types, ParticipationFlags. -/
theorem getActiveValidatorIndices_eq_nil_of_eight_le
    {state : BeaconState preset fork} {altair : .altair ≤ fork} {flagIndex : UInt64}
    {epoch : Epoch} {result : List ValidatorIndex} (large : 8 ≤ flagIndex)
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok result) :
    getActiveValidatorIndices state epoch = [] := by
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨activeIndices, checked, read, readOk, -⟩ := computed
    obtain rfl := getActiveValidatorIndicesChecked_ok checked
    cases hactive : getActiveValidatorIndices state epoch with
    | nil => rfl
    | cons first rest =>
      rw [hactive] at readOk
      obtain ⟨one, oneOk, -⟩ := bind_ok_iff.mp (by simpa only [List.mapM_cons] using readOk)
      -- The read of the first index fails: on its flags, or on the flag index.
      split at oneOk
      · simp only [throw, throwThe, MonadExceptOf.throw] at oneOk
        cases oneOk
      · cases oneOk
  · cases computed

/-- At a flag index of 8 or more, a lookup of participants that succeeds returns none.

The Altair beacon chain specification makes the flags one byte, §Types, ParticipationFlags. -/
theorem getUnslashedParticipatingIndices_eq_nil_of_eight_le {state : BeaconState preset fork}
    {altair : .altair ≤ fork} {flagIndex : UInt64} {epoch : Epoch} {result : List ValidatorIndex}
    (large : 8 ≤ flagIndex)
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok result) :
    result = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun index member => by
    have active := (mem_getUnslashedParticipatingIndices computed index member).1
    rw [getActiveValidatorIndices_eq_nil_of_eight_le large computed] at active
    cases active

/-- An attestation earns flags only when its source is the justified checkpoint to vote for. -/
theorem getAttestationParticipationFlagIndices_spec {state : BeaconState preset fork}
    {data : AttestationData} {inclusionDelay : UInt64} {parentSlot : Slot} {flags : List UInt64}
    -- The flags that the attestation earns are `flags`.
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok flags) :
    -- The source is the current justified checkpoint for a current target, else the previous one.
    data.source = (if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint) ∧
      -- The flags are the source, target and head flags, each at most once and in that order.
      flags.Sublist
        [TIMELY_SOURCE_FLAG_INDEX, TIMELY_TARGET_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX] := by
  unfold getAttestationParticipationFlagIndices at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, computed⟩ := computed
  by_cases matching : data.source = (if data.target.epoch = getCurrentEpoch state then
      state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true matching)] at computed
    cases computed
    refine ⟨matching, ?_⟩
    show List.Sublist _
      ([TIMELY_SOURCE_FLAG_INDEX] ++ [TIMELY_TARGET_FLAG_INDEX] ++ [TIMELY_HEAD_FLAG_INDEX])
    have single : ∀ (condition : Prop) [Decidable condition] (flag : UInt64),
        List.Sublist (if condition then [flag] else []) [flag] := by
      intro condition _ flag
      split <;> simp
    exact ((single _ _).append (single _ _)).append (single _ _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false matching)] at computed
    cases computed

/-- From Gloas, a vote for the block of its own slot matches its payload when its index is zero.

Any other index is an error. -/
theorem payloadMatches_of_sameSlot {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {data : AttestationData} {parentSlot : Slot}
    (same : isAttestationSameSlot state data = .ok true) :
    payloadMatches state gloas data parentSlot =
      if data.index = 0 then .ok true else .error (.sameSlotIndexNotZero data.index) := by
  unfold payloadMatches
  simp only [same, bind, Except.bind, ↓reduceIte]
  split <;> rfl

/-- From Gloas, a vote for an earlier block matches its payload when its index is the bit.

Before PQ the bit is the availability of the payload at the parent slot.

From PQ it is the one at the slot of the latest block at or before the slot of the vote. -/
theorem payloadMatches_of_not_sameSlot {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {data : AttestationData} {parentSlot blockSlot : Slot}
    {available : Bool}
    (notSame : isAttestationSameSlot state data = .ok false)
    (located : (if .pq ≤ fork then getLatestBlockSlot state data.slot parentSlot
      else pure parentSlot) = .ok blockSlot)
    (bit : (state.executionPayloadAvailability gloas).bits[
      (blockSlot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some available) :
    payloadMatches state gloas data parentSlot =
      .ok (data.index == if available then 1 else 0) := by
  unfold payloadMatches
  simp only [notSame, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
  by_cases pq : .pq ≤ fork
  · simp only [pq, ↓reduceIte] at located ⊢
    simp only [located, bit]
    rfl
  · simp only [pq, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at located ⊢
    subst located
    simp only [bit]

/-- From Gloas, an attestation earns the head flag only when its payload vote matches. -/
theorem payloadMatches_of_head {state : BeaconState preset fork} (gloas : .glamsterdam ≤ fork)
    {data : AttestationData} {inclusionDelay : UInt64} {parentSlot : Slot} {flags : List UInt64}
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok flags)
    (head : TIMELY_HEAD_FLAG_INDEX ∈ flags) :
    payloadMatches state gloas data parentSlot = .ok true := by
  unfold getAttestationParticipationFlagIndices at computed
  simp only [gloas, ↓reduceDIte, bind_ok_iff] at computed
  obtain ⟨_, _, payload, payloadOk, _, _, computed⟩ := computed
  by_cases matching : data.source = (if data.target.epoch = getCurrentEpoch state then
      state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true matching)] at computed
    cases computed
    simp only [List.mem_append] at head
    rcases head with (source | target) | head
    · split at source <;> simp_all [TIMELY_SOURCE_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX]
    · split at target <;> simp_all [TIMELY_TARGET_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX]
    · cases payload
      · simp at head
      · exact payloadOk
  · rw [ite_eq_right_of_eq_false _ _ (eq_false matching)] at computed
    cases computed

/-- Whether a vote is for the block of its own slot reads only the slot and the block roots. -/
theorem isAttestationSameSlot_congr {state other : BeaconState preset fork}
    (slot : other.slot = state.slot) (roots : other.blockRoots = state.blockRoots)
    (data : AttestationData) :
    isAttestationSameSlot other data = isAttestationSameSlot state data := by
  simp only [isAttestationSameSlot, getBlockRootAtSlot_congr slot roots]

/-- The search back for the slot of a block reads only the slot and the block roots. -/
theorem latestBlockSlotSearch_congr {state other : BeaconState preset fork}
    (slot : other.slot = state.slot) (roots : other.blockRoots = state.blockRoots) (root : Root) :
    ∀ start : Slot,
      latestBlockSlotSearch other root start = latestBlockSlotSearch state root start := by
  -- The search recurses on the slot as a natural number.
  suffices counted : ∀ count (start : Slot), start.toNat = count →
      latestBlockSlotSearch other root start = latestBlockSlotSearch state root start from
    fun start => counted _ start rfl
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro start counted
    conv =>
      lhs
      rw [latestBlockSlotSearch]
    conv =>
      rhs
      rw [latestBlockSlotSearch]
    rw [slot]
    by_cases inside : 0 < start.toNat ∧
        state.slot.toNat < start.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat
    · simp only [inside, getBlockRootAtSlot_congr slot roots]
      -- The slot before is smaller, so the search from it agrees.
      have smaller : (start - 1).toNat < count := by
        rw [← counted, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
        simp
        omega
      rw [ih _ smaller (start - 1) rfl]
    · simp only [inside, ↓reduceDIte]

/-- The slot of the latest block at or before a slot reads only the slot and the block roots. -/
theorem getLatestBlockSlot_congr {state other : BeaconState preset fork}
    (slot : other.slot = state.slot) (roots : other.blockRoots = state.blockRoots)
    (start parentSlot : Slot) :
    getLatestBlockSlot other start parentSlot = getLatestBlockSlot state start parentSlot := by
  simp only [getLatestBlockSlot, getBlockRootAtSlot_congr slot roots,
    latestBlockSlotSearch_congr slot roots]

/-- Backtracking for the latest block slot returns the start of the run carrying `root`. -/
private theorem latestBlockSlotSearch_spec {state : BeaconState preset fork} {root : Root} :
    -- For every starting slot and returned slot of the backtracking search:
    ∀ (count : Nat) (start : Slot), start.toNat = count → ∀ found : Slot,
      -- The search returns `found`.
      latestBlockSlotSearch state root start = .ok found →
      -- The returned slot is at most `start`.
      found ≤ start ∧
        -- Every slot after `found` up to `start` has `root` at its predecessor.
        (∀ u : Slot, found < u → u ≤ start → getBlockRootAtSlot state (u - 1) = .ok root) ∧
        -- The search stops at slot 0, the historical window edge, or a differing predecessor.
        (found = 0 ∨
          found.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ state.slot.toNat ∨
          getBlockRootAtSlot state (found - 1) ≠ .ok root) := by
  intro count
  induction count with
  | zero =>
    intro start counted found searchOk
    rw [latestBlockSlotSearch.eq_def] at searchOk
    have outside : ¬ (0 < start.toNat ∧
        state.slot.toNat < start.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) := by omega
    rw [dite_eq_right outside] at searchOk
    cases Except.ok.inj searchOk
    refine ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_refl _), fun u gt le =>
      absurd (UInt64.le_iff_toNat_le.mp le) (Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp gt)),
      Or.inl (UInt64.toNat.inj (by simp [counted]))⟩
  | succ count ih =>
    intro start counted found searchOk
    rw [latestBlockSlotSearch.eq_def] at searchOk
    by_cases inside : 0 < start.toNat ∧
        state.slot.toNat < start.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat
    · rw [dite_eq_left inside] at searchOk
      cases prevOk : getBlockRootAtSlot state (start - 1) with
      | error e =>
        rw [prevOk] at searchOk
        change Except.error e = Except.ok found at searchOk
        cases searchOk
      | ok prev =>
        rw [prevOk] at searchOk
        change (if prev = root then latestBlockSlotSearch state root (start - 1)
          else Except.ok start) = Except.ok found at searchOk
        by_cases same : prev = root
        · rw [ite_eq_left same] at searchOk
          have predCount : (start - 1).toNat = count := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
            simp
            omega
          obtain ⟨lePred, runPred, stopPred⟩ := ih (start - 1) predCount found searchOk
          refine ⟨UInt64.le_iff_toNat_le.mpr (by
            have leNat := UInt64.le_iff_toNat_le.mp lePred
            omega), fun u gt le => ?_, stopPred⟩
          by_cases atStart : u = start
          · subst atStart
            rw [prevOk, same]
          · exact runPred u gt (by
              rw [UInt64.le_iff_toNat_le, predCount]
              have leNat := UInt64.le_iff_toNat_le.mp le
              have neNat : u.toNat ≠ start.toNat := fun eq => atStart (UInt64.toNat.inj eq)
              omega)
        · rw [ite_eq_right same] at searchOk
          cases Except.ok.inj searchOk
          refine ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_refl _), fun u gt le =>
            absurd (UInt64.le_iff_toNat_le.mp le) (Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp gt)),
            Or.inr (Or.inr ?_)⟩
          rw [prevOk]
          exact fun eq => same (Except.ok.inj eq)
    · rw [dite_eq_right inside] at searchOk
      cases Except.ok.inj searchOk
      refine ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_refl _), fun u gt le =>
        absurd (UInt64.le_iff_toNat_le.mp le) (Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp gt)), ?_⟩
      by_cases zero : start.toNat = 0
      · exact Or.inl (UInt64.toNat.inj (by simp [zero]))
      · exact Or.inr (Or.inl (by
          have out : ¬ state.slot.toNat <
              start.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat :=
            fun lt => inside ⟨by omega, lt⟩
          omega))

/-- Before the parent slot, the latest block slot is at most the queried slot. -/
theorem getLatestBlockSlot_le {state : BeaconState preset fork} {start parentSlot found : Slot}
    -- The queried slot precedes the parent slot.
    (before : start < parentSlot)
    -- The lookup returns `found`.
    (computed : getLatestBlockSlot state start parentSlot = .ok found) :
    -- The returned slot is at most `start`.
    found ≤ start := by
  unfold getLatestBlockSlot at computed
  have notLe : ¬ parentSlot ≤ start := UInt64.not_le.mpr before
  rw [ite_eq_right notLe] at computed
  obtain ⟨root, _, searchOk⟩ := bind_ok_iff.mp computed
  exact (latestBlockSlotSearch_spec start.toNat start rfl found searchOk).1

/-- Every slot strictly between the latest block slot and the queried slot shares its root. -/
theorem getBlockRootAtSlot_of_getLatestBlockSlot {state : BeaconState preset fork}
    {start parentSlot found : Slot} {root : Root}
    -- The queried slot precedes the parent slot.
    (before : start < parentSlot)
    -- The state holds `root` at `start`.
    (atStart : getBlockRootAtSlot state start = .ok root)
    -- The lookup returns `found`.
    (computed : getLatestBlockSlot state start parentSlot = .ok found) :
    -- Every slot after `found` up to `start` has `root` at its predecessor.
    ∀ u : Slot, found < u → u ≤ start → getBlockRootAtSlot state (u - 1) = .ok root := by
  unfold getLatestBlockSlot at computed
  have notLe : ¬ parentSlot ≤ start := UInt64.not_le.mpr before
  rw [ite_eq_right notLe, atStart] at computed
  exact (latestBlockSlotSearch_spec start.toNat start rfl found computed).2.1

/-- Before the parent slot, the latest block slot stops at genesis, window edge, or a new root. -/
theorem getLatestBlockSlot_stop {state : BeaconState preset fork}
    {start parentSlot found : Slot} {root : Root}
    -- The queried slot precedes the parent slot.
    (before : start < parentSlot)
    -- The state holds `root` at `start`.
    (atStart : getBlockRootAtSlot state start = .ok root)
    -- The lookup returns `found`.
    (computed : getLatestBlockSlot state start parentSlot = .ok found) :
    -- Either `found` is slot 0, lies outside the root window, or its predecessor differs.
    found = 0 ∨
      found.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ state.slot.toNat ∨
      getBlockRootAtSlot state (found - 1) ≠ .ok root := by
  unfold getLatestBlockSlot at computed
  have notLe : ¬ parentSlot ≤ start := UInt64.not_le.mpr before
  rw [ite_eq_right notLe, atStart] at computed
  exact (latestBlockSlotSearch_spec start.toNat start rfl found computed).2.2

/-- The root of the block at the start of an epoch reads only the slot and the block roots. -/
theorem getBlockRoot_congr {state other : BeaconState preset fork}
    (slot : other.slot = state.slot) (roots : other.blockRoots = state.blockRoots)
    (epoch : Epoch) : getBlockRoot other epoch = getBlockRoot state epoch := by
  simp only [getBlockRoot, getBlockRootAtSlot_congr slot roots]

/-- From Gloas, the payload vote reads the slot, the block roots and the payload bits. -/
theorem payloadMatches_congr {state other : BeaconState preset fork}
    (slot : other.slot = state.slot) (roots : other.blockRoots = state.blockRoots)
    (gloas : .glamsterdam ≤ fork)
    (availability : other.executionPayloadAvailability gloas =
      state.executionPayloadAvailability gloas)
    (data : AttestationData) (parentSlot : Slot) :
    payloadMatches other gloas data parentSlot = payloadMatches state gloas data parentSlot := by
  simp only [payloadMatches, isAttestationSameSlot_congr slot roots,
    getLatestBlockSlot_congr slot roots, availability]

/-- The flags of an attestation read the slot, the block roots and the justified checkpoints.

From Gloas they also read the payload bits. -/
theorem getAttestationParticipationFlagIndices_congr {state other : BeaconState preset fork}
    (slot : other.slot = state.slot) (roots : other.blockRoots = state.blockRoots)
    (current : other.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint)
    (previous : other.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint)
    (availability : ∀ gloas : .glamsterdam ≤ fork, other.executionPayloadAvailability gloas =
      state.executionPayloadAvailability gloas)
    (data : AttestationData) (inclusionDelay : UInt64) (parentSlot : Slot) :
    getAttestationParticipationFlagIndices other data inclusionDelay parentSlot =
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot := by
  unfold getAttestationParticipationFlagIndices
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [getCurrentEpoch, slot, current, previous, gloas, ↓reduceDIte,
      getBlockRoot_congr slot roots, getBlockRootAtSlot_congr slot roots,
      payloadMatches_congr slot roots gloas (availability gloas)]
    rfl
  · simp only [getCurrentEpoch, slot, current, previous, gloas, ↓reduceDIte,
      getBlockRoot_congr slot roots, getBlockRootAtSlot_congr slot roots]
    rfl

/-- From Altair, the base reward of a validator is the base reward per increment.

It counts once for each whole increment of the effective balance of the validator. -/
theorem getBaseReward_eq_mul_of_altair {state : BeaconState preset fork}
    (altair : .altair ≤ fork) {total perIncrement base : Gwei} {index : ValidatorIndex}
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    (computed : getBaseReward state total index = .ok base) :
    ∃ validator, state.validators.data[index.toNat]? = some validator ∧
      base.toNat = validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        perIncrement.toNat := by
  simp only [getBaseReward, altair, ↓reduceIte, bind_ok_iff, per, Except.ok.injEq,
    exists_eq_left', liftArith, mapError_ok_iff, mulChecked_ok_iff] at computed
  obtain ⟨validator, found, -, product⟩ := computed
  refine ⟨validator, ?_, by rw [product, UInt64.toNat_div]⟩
  unfold getValidator at found
  split at found
  · rename_i read
    cases found
    exact read
  · cases found

/-- The base reward reads only the effective balance of its validator, the total and the fork. -/
theorem getBaseReward_congr {f h : Base.Fork} {a : BeaconState preset f}
    {b : BeaconState preset h} {total : Gwei} {first second : ValidatorIndex}
    -- The first index is in the registry, since the error of a missing validator names its index.
    (inside : first.toNat < a.validators.data.size)
    -- The two indices read the same effective balance, or both read no validator.
    (same : (a.validators.data[first.toNat]?).map (·.effectiveBalance) =
      (b.validators.data[second.toNat]?).map (·.effectiveBalance))
    -- The two validators may sit in one state, or in two states whose forks agree on Altair.
    (altair : Base.Fork.altair ≤ f ↔ Base.Fork.altair ≤ h := by rfl) :
    -- The two validators read the same base reward.
    getBaseReward a total first = getBaseReward b total second := by
  unfold getBaseReward getValidator
  rw [Array.getElem?_eq_getElem inside] at same ⊢
  -- The second index is in its registry too, with the same effective balance.
  cases found : b.validators.data[second.toNat]? <;>
    simp only [found, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at same
  simp only [bind, Except.bind, same, altair]

/-- Before PQ the least inclusion delay is `MIN_ATTESTATION_INCLUSION_DELAY`. -/
theorem minAttestationInclusionDelay_of_lt_pq (before : fork < .pq) :
    minAttestationInclusionDelay preset fork = preset.MIN_ATTESTATION_INCLUSION_DELAY := by
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [minAttestationInclusionDelay, notPq, ↓reduceIte]

/-- From PQ the least inclusion delay is `MIN_ATTESTATION_INCLUSION_DELAY_PQ`. -/
theorem minAttestationInclusionDelay_of_pq_le (pq : .pq ≤ fork) :
    minAttestationInclusionDelay preset fork = preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ := by
  simp only [minAttestationInclusionDelay, pq, ↓reduceIte]

end EthLib.Consensus
