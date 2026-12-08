module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Participation
public import EthLib.Consensus.Proofs.Accessors
import Mathlib.Data.Nat.Sqrt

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

/-- The flags of an attestation, on every input.

Two roots and, from Gloas, the payload vote must read, and the source must be the one to vote for.

The flags are then the source, target and head flags that the delay and the matches allow. -/
theorem getAttestationParticipationFlagIndices_eq_ok_iff {state : BeaconState preset fork}
    {data : AttestationData} {inclusionDelay : UInt64} {parentSlot : Slot} {flags : List UInt64} :
    -- The rule gives `flags` exactly when the reads and checks below hold.
    getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok flags ↔
      -- The target root, the payload vote and the head root are what the three reads give.
      ∃ targetRoot payload headRoot,
        -- The root at the start of the target epoch reads.
        getBlockRoot state data.target.epoch = .ok targetRoot ∧
        -- From Gloas the payload vote is valid and reads.
        (if gloas : .glamsterdam ≤ fork then payloadMatches state gloas data parentSlot
          else .ok true) = .ok payload ∧
        -- The root at the slot of the vote reads.
        getBlockRootAtSlot state data.slot = .ok headRoot ∧
        -- The source is the current justified checkpoint for a target in the current epoch.
        --
        -- Otherwise it is the previous one.
        data.source = (if data.target.epoch = getCurrentEpoch state then
          state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint) ∧
        flags =
          -- The source flag, at a delay of at most the integer square root of `SLOTS_PER_EPOCH`.
          (if inclusionDelay ≤ integerSquareroot preset.SLOTS_PER_EPOCH then
            [TIMELY_SOURCE_FLAG_INDEX] else []) ++
          -- The target flag, for the target root.
          --
          -- Before Deneb its delay is at most `SLOTS_PER_EPOCH`.
          (if data.target.root = targetRoot ∧
              (.dencun ≤ fork ∨ inclusionDelay ≤ preset.SLOTS_PER_EPOCH) then
            [TIMELY_TARGET_FLAG_INDEX] else []) ++
          -- The head flag, for the target root, the head root and the payload vote.
          --
          -- Its delay is exactly the least inclusion delay of the fork.
          (if data.target.root = targetRoot ∧ data.beaconBlockRoot = headRoot ∧ payload = true ∧
              inclusionDelay = minAttestationInclusionDelay preset fork then
            [TIMELY_HEAD_FLAG_INDEX] else []) := by
  constructor
  · intro computed
    unfold getAttestationParticipationFlagIndices at computed
    simp only [bind_ok_iff] at computed
    obtain ⟨targetRoot, target, payload, paid, headRoot, head, computed⟩ := computed
    refine ⟨targetRoot, payload, headRoot, target, paid, head, ?_⟩
    by_cases matching : data.source = (if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true matching)] at computed
      cases computed
      refine ⟨matching, ?_⟩
      simp only [matching, BEq.rfl, Bool.true_and, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
        decide_eq_true_eq, and_assoc, List.append_assoc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false matching)] at computed
      cases computed
  · rintro ⟨targetRoot, payload, headRoot, target, paid, head, matching, rfl⟩
    unfold getAttestationParticipationFlagIndices
    simp only [bind_ok_iff]
    refine ⟨targetRoot, target, payload, paid, headRoot, head, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true matching)]
    simp only [pure, Except.pure, matching, BEq.rfl, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      Bool.or_eq_true, decide_eq_true_eq, and_assoc, List.append_assoc]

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
  obtain ⟨_, _, _, _, _, _, matching, rfl⟩ :=
    getAttestationParticipationFlagIndices_eq_ok_iff.mp computed
  refine ⟨matching, ?_⟩
  show List.Sublist _
    ([TIMELY_SOURCE_FLAG_INDEX] ++ [TIMELY_TARGET_FLAG_INDEX] ++ [TIMELY_HEAD_FLAG_INDEX])
  have single : ∀ (condition : Prop) [Decidable condition] (flag : UInt64),
      List.Sublist (if condition then [flag] else []) [flag] := by
    intro condition _ flag
    split <;> simp
  exact ((single _ _).append (single _ _)).append (single _ _)

/-- An attestation earns the head flag only at the least inclusion delay of the fork. -/
theorem inclusionDelay_eq_of_head_mem {state : BeaconState preset fork}
    {data : AttestationData} {inclusionDelay : UInt64} {parentSlot : Slot} {flags : List UInt64}
    -- The flags that the attestation earns are `flags`.
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok flags)
    -- They hold the head flag.
    (head : TIMELY_HEAD_FLAG_INDEX ∈ flags) :
    -- The delay is the least inclusion delay of the fork.
    inclusionDelay = minAttestationInclusionDelay preset fork := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := getAttestationParticipationFlagIndices_eq_ok_iff.mp computed
  simp only [List.mem_append] at head
  rcases head with (source | target) | head
  · split at source <;> simp_all [TIMELY_SOURCE_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX]
  · split at target <;> simp_all [TIMELY_TARGET_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX]
  · split at head
    · rename_i matching
      obtain ⟨-, -, -, delay⟩ := matching
      exact delay
    · simp at head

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
    simp only [located, readCircular_ok_iff.mpr bit]
    rfl
  · simp only [pq, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at located ⊢
    subst located
    simp only [readCircular_ok_iff.mpr bit]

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

/-- The search back from a slot returns the start of the run of earlier slots that hold `root`. -/
private theorem latestBlockSlotSearch_spec {state : BeaconState preset fork} {root : Root}
    {start found : Slot}
    -- The search returns `found`.
    (searchOk : latestBlockSlotSearch state root start = .ok found) :
    -- The returned slot is at most `start`.
    found ≤ start ∧
      -- Every slot from `found` to the one before `start` holds `root`.
      (∀ slot : Slot, found ≤ slot → slot < start → getBlockRootAtSlot state slot = .ok root) ∧
      -- The search stops at slot 0.
      (found = 0 ∨
        -- Or the slot before it is outside the root window.
        found.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ state.slot.toNat ∨
        -- Or the slot before it holds a root other than `root`.
        ∃ previous, getBlockRootAtSlot state (found - 1) = .ok previous ∧ previous ≠ root) := by
  induction start using latestBlockSlotSearch.induct state with
  | case1 start inside ih =>
    rw [latestBlockSlotSearch, dite_eq_left inside] at searchOk
    cases previousOk : getBlockRootAtSlot state (start - 1) with
    | error error =>
      simp [previousOk, bind, Except.bind] at searchOk
    | ok previous =>
      simp only [previousOk, bind, Except.bind] at searchOk
      have predecessor : (start - 1).toNat = start.toNat - 1 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_one]; omega))
      by_cases same : previous = root
      · -- The slot before holds the same root, so the search goes on from there.
        rw [ite_eq_left same] at searchOk
        obtain ⟨atMost, run, stop⟩ := ih searchOk
        have atMostNat := UInt64.le_iff_toNat_le.mp atMost
        refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), fun slot low high => ?_, stop⟩
        have lowNat := UInt64.le_iff_toNat_le.mp low
        have highNat := UInt64.lt_iff_toNat_lt.mp high
        by_cases last : slot.toNat = start.toNat - 1
        · rw [UInt64.toNat.inj (last.trans predecessor.symm), previousOk, same]
        · exact run slot low (UInt64.lt_iff_toNat_lt.mpr (by omega))
      · -- The slot before holds another root, so the search stops at `start`.
        rw [ite_eq_right same] at searchOk
        cases Except.ok.inj searchOk
        exact ⟨UInt64.le_refl _, fun _ low high => absurd high (UInt64.not_lt.mpr low),
          Or.inr (Or.inr ⟨previous, previousOk, same⟩)⟩
  | case2 start outside =>
    rw [latestBlockSlotSearch, dite_eq_right outside] at searchOk
    cases Except.ok.inj searchOk
    refine ⟨UInt64.le_refl _, fun _ low high => absurd high (UInt64.not_lt.mpr low), ?_⟩
    by_cases zero : found.toNat = 0
    · exact Or.inl (UInt64.toNat.inj (by simp [zero]))
    · exact Or.inr (Or.inl (by omega))

/-- From PQ, the lookup of the latest block slot returns at most the queried slot. -/
theorem getLatestBlockSlot_le {state : BeaconState preset fork} {start parentSlot found : Slot}
    -- The lookup returns `found`.
    (computed : getLatestBlockSlot state start parentSlot = .ok found) :
    -- The returned slot is at most `start`.
    found ≤ start := by
  unfold getLatestBlockSlot at computed
  by_cases parentLe : parentSlot ≤ start
  · -- From the parent slot on, the lookup returns the parent slot.
    rw [ite_eq_left parentLe] at computed
    cases Except.ok.inj computed
    exact parentLe
  · rw [ite_eq_right parentLe] at computed
    obtain ⟨_, _, searchOk⟩ := bind_ok_iff.mp computed
    exact (latestBlockSlotSearch_spec searchOk).1

/-- From PQ, before the parent slot, a slot's root is held back to its latest block slot. -/
theorem getBlockRootAtSlot_of_getLatestBlockSlot {state : BeaconState preset fork}
    {start parentSlot found : Slot} {root : Root}
    -- The queried slot precedes the parent slot.
    (before : start < parentSlot)
    -- The state holds `root` at `start`.
    (atStart : getBlockRootAtSlot state start = .ok root)
    -- The lookup returns `found`.
    (computed : getLatestBlockSlot state start parentSlot = .ok found) :
    -- Every slot from `found` up to `start` holds `root`.
    ∀ slot : Slot, found ≤ slot → slot ≤ start → getBlockRootAtSlot state slot = .ok root := by
  unfold getLatestBlockSlot at computed
  rw [ite_eq_right (UInt64.not_le.mpr before), atStart] at computed
  intro slot low high
  by_cases last : slot = start
  · rw [last, atStart]
  · exact (latestBlockSlotSearch_spec computed).2.1 slot low
      (UInt64.lt_iff_toNat_lt.mpr (by
        have highNat := UInt64.le_iff_toNat_le.mp high
        have neNat : slot.toNat ≠ start.toNat := fun eq => last (UInt64.toNat.inj eq)
        omega))

/-- From PQ, before the parent slot, the latest block slot is slot 0 or the oldest slot kept.

Otherwise the slot before it holds another root. -/
theorem getLatestBlockSlot_stop {state : BeaconState preset fork}
    {start parentSlot found : Slot} {root : Root}
    -- The queried slot precedes the parent slot.
    (before : start < parentSlot)
    -- The state holds `root` at `start`.
    (atStart : getBlockRootAtSlot state start = .ok root)
    -- The lookup returns `found`.
    (computed : getLatestBlockSlot state start parentSlot = .ok found) :
    -- Either `found` is slot 0.
    found = 0 ∨
      -- Or `found` is the oldest slot whose root the state keeps.
      found.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat = state.slot.toNat ∨
      -- Or the slot before it holds a root other than `root`.
      ∃ previous, getBlockRootAtSlot state (found - 1) = .ok previous ∧ previous ≠ root := by
  -- The state keeps the root at `found`, so `found` is in the root window.
  obtain ⟨-, -, within, -⟩ := getBlockRootAtSlot_ok_iff.mp
    (getBlockRootAtSlot_of_getLatestBlockSlot before atStart computed found (UInt64.le_refl _)
      (getLatestBlockSlot_le computed))
  unfold getLatestBlockSlot at computed
  rw [ite_eq_right (UInt64.not_le.mpr before), atStart] at computed
  rcases (latestBlockSlotSearch_spec computed).2.2 with zero | outside | other
  · exact Or.inl zero
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr other)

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
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) {total base : Gwei} {index : ValidatorIndex}
    -- The base reward at the index is `base`, for the total active balance `total`.
    (computed : getBaseReward state total index = .ok base) :
    -- The index names some `validator`.
    ∃ validator perIncrement, state.validators.data[index.toNat]? = some validator ∧
      -- The base reward per increment at that total is `perIncrement`.
      getBaseRewardPerIncrement preset total = .ok perIncrement ∧
      -- The base reward is their product, with the effective balance in whole increments.
      base.toNat = validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        perIncrement.toNat := by
  simp only [getBaseReward, altair, ↓reduceIte, bind_ok_iff, liftArith, mapError_ok_iff,
    mulChecked_ok_iff, divChecked_ok_iff_div_eq] at computed
  obtain ⟨validator, found, _, ⟨-, rfl⟩, perIncrement, per, -, product⟩ := computed
  refine ⟨validator, perIncrement, ?_, per, by rw [product, UInt64.toNat_div]⟩
  unfold getValidator at found
  split at found
  · rename_i read
    cases found
    exact read
  · cases found

/-- The base reward of a validator divides by zero exactly on a zero divisor that it reaches.

From Altair that divisor is the increment or the root of the total, and before it the root. -/
theorem getBaseReward_eq_divisionByZero_iff {state : BeaconState preset fork} {total : Gwei}
    {index : ValidatorIndex} {validator : Validator}
    -- The index names `validator`.
    (found : getValidator state index = .ok validator) :
    -- The base reward fails with a division by zero exactly in the cases below.
    getBaseReward state total index = .error (.arith .divisionByZero) ↔
      if .altair ≤ fork then
        -- From Altair, the increment is zero.
        preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∨
          -- Or the total is zero, and the product for one increment fits in 64 bits.
          (total = 0 ∧ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
      -- Before Altair, the total is zero, and the product for the validator fits in 64 bits.
      else total = 0 ∧
        validator.effectiveBalance.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64 := by
  have root (amount : Gwei) : integerSquareroot amount = 0 ↔ amount = 0 := by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, toNat_integerSquareroot]
    exact Nat.sqrt_eq_zero
  unfold getBaseReward getBaseRewardPerIncrement
  simp only [found, ok_bind]
  split
  · by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
    · simp [zero, divChecked, liftArith, Except.mapError, bind, Except.bind]
    · by_cases fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
      · by_cases empty : total = 0
        · simp [zero, divChecked, mulChecked_of_lt fits, root, empty, fits, liftArith,
            Except.mapError, bind, Except.bind]
        · simp only [divChecked, zero, root, empty, ↓reduceIte, mulChecked_of_lt fits, liftArith,
            Except.mapError, bind, Except.bind, false_and, or_self, iff_false]
          -- With both divisors positive, only the last product can fail, by an overflow.
          cases product : mulChecked
              (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT)
              (preset.EFFECTIVE_BALANCE_INCREMENT * preset.BASE_REWARD_FACTOR /
                integerSquareroot total) with
          | ok _ => simp
          | error fault => rw [(mulChecked_error_iff.mp product).1]; simp
      · simp [zero, divChecked, mulChecked, fits, liftArith, Except.mapError, bind, Except.bind]
  · by_cases fits : validator.effectiveBalance.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
    · by_cases empty : total = 0
      · simp [divChecked, mulChecked_of_lt fits, root, empty, fits, liftArith, Except.mapError,
          bind, Except.bind]
      · simp [divChecked, mulChecked_of_lt fits, root, empty, liftArith, Except.mapError, bind,
          Except.bind, pure, Except.pure]
    · simp [mulChecked, fits, liftArith, Except.mapError, bind, Except.bind]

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

/-- From PQ, the search back from a slot answers the start of a run of slots with a root.

The slot must be before the slot of the state, and its bound must fit.

The slots from the start up to the slot must read the root.

The run must stop at its start: at slot 0, at the oldest root kept, or after another root. -/
private theorem latestBlockSlotSearch_of_run {state : BeaconState preset fork}
    {blockRoot : Root} {found : Slot} :
    -- The slot is before the slot of the state, and its bound fits.
    ∀ (count : Nat) (slot : Slot), slot.toNat = count → slot.toNat < state.slot.toNat →
      slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 →
      -- `found` is at most the slot.
      found ≤ slot →
      -- Every slot from `found` up to the slot reads the root.
      (∀ middle : Slot, found ≤ middle → middle < slot →
        getBlockRootAtSlot state middle = .ok blockRoot) →
      -- The run stops at `found`: at slot 0, at the oldest root kept, or after another root.
      (found = 0 ∨
        found.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ state.slot.toNat ∨
        ∃ previous, getBlockRootAtSlot state (found - 1) = .ok previous ∧
          previous ≠ blockRoot) →
      -- The search then answers `found`.
      latestBlockSlotSearch state blockRoot slot = .ok found := by
  intro count
  induction count using Nat.strongRecOn with
  | _ count ih =>
    intro slot counted before fits atMost run stop
    have atMostNat := UInt64.le_iff_toNat_le.mp atMost
    rw [latestBlockSlotSearch]
    split
    · rename_i inside
      -- The slot before keeps a root, since it is before the slot of the state and recent.
      have previous : (slot - 1).toNat = slot.toNat - 1 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
      obtain ⟨root, rootOk⟩ := getBlockRootAtSlot_exists (state := state) (slot := slot - 1)
        (by omega) (by omega) (by omega) (by omega)
      simp only [rootOk, bind, Except.bind]
      split
      · -- The same root: the run cannot stop at the slot, so the search goes on below it.
        rename_i same
        have below : found.toNat ≠ slot.toNat := by
          intro atStart
          have : found = slot := UInt64.toNat_inj.mp atStart
          rw [this] at stop
          rcases stop with zero | old | ⟨other, otherOk, differs⟩
          · have := congrArg UInt64.toNat zero
            simp only [UInt64.toNat_zero] at this
            omega
          · omega
          · rw [rootOk] at otherOk
            cases otherOk
            exact differs same
        exact ih (slot.toNat - 1) (by omega) (slot - 1) previous (by omega) (by omega)
          (UInt64.le_iff_toNat_le.mpr (by omega))
          (fun middle low high => run middle low
            (UInt64.lt_iff_toNat_lt.mpr (by have := UInt64.lt_iff_toNat_lt.mp high; omega)))
          stop
      · -- Another root: the run cannot pass the slot before, so the search stops at the slot.
        rename_i other
        simp only [pure, Except.pure, Except.ok.injEq]
        apply UInt64.toNat_inj.mp
        refine Classical.byContradiction fun moved => ?_
        have read := run (slot - 1) (UInt64.le_iff_toNat_le.mpr (by omega))
          (UInt64.lt_iff_toNat_lt.mpr (by omega))
        rw [rootOk] at read
        cases read
        exact other rfl
    · -- Out of range: the slot before keeps no root, so the search stops at the slot.
      rename_i outside
      simp only [pure, Except.pure, Except.ok.injEq]
      apply UInt64.toNat_inj.mp
      refine Classical.byContradiction fun moved => ?_
      have previous : (slot - 1).toNat = slot.toNat - 1 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
      obtain ⟨-, -, within, -⟩ := getBlockRootAtSlot_ok_iff.mp
        (run (slot - 1) (UInt64.le_iff_toNat_le.mpr (by omega))
          (UInt64.lt_iff_toNat_lt.mpr (by omega)))
      exact outside (by omega)

/-- From PQ, the slot of the latest block at or before a slot, as the specification reads it.

A parent slot at or before the slot answers.

Otherwise the slot must read a root, and the answer starts the run of slots that read it.

That run stops at slot 0, at the oldest root that the state keeps, or after another root. -/
theorem getLatestBlockSlot_eq_ok_iff {state : BeaconState preset fork}
    {slot parentSlot found : Slot} :
    -- The function answers `found` exactly when one of two cases holds.
    getLatestBlockSlot state slot parentSlot = .ok found ↔
      -- A parent slot at or before the slot answers, and otherwise the slot reads a root.
      if parentSlot ≤ slot then found = parentSlot
      else ∃ blockRoot, getBlockRootAtSlot state slot = .ok blockRoot ∧
        -- The answer is at most the slot.
        found ≤ slot ∧
        -- Every slot from the answer up to the slot reads that root.
        (∀ middle : Slot, found ≤ middle → middle < slot →
          getBlockRootAtSlot state middle = .ok blockRoot) ∧
        -- The run stops at the answer: at slot 0, at the oldest root kept, or after another root.
        (found = 0 ∨
          found.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ state.slot.toNat ∨
          ∃ previous, getBlockRootAtSlot state (found - 1) = .ok previous ∧
            previous ≠ blockRoot) := by
  unfold getLatestBlockSlot
  split
  · simp only [pure, Except.pure, Except.ok.injEq]
    exact eq_comm
  · cases read : getBlockRootAtSlot state slot with
    | error fault => simp [bind, Except.bind]
    | ok blockRoot =>
      obtain ⟨before, fits, -, -⟩ := getBlockRootAtSlot_ok_iff.mp read
      simp only [bind, Except.bind]
      constructor
      · -- The search answers the start of the run that reads the root.
        exact fun searchOk => ⟨blockRoot, rfl, latestBlockSlotSearch_spec searchOk⟩
      · -- The start of that run is what the search answers.
        rintro ⟨other, same, atMost, run, stop⟩
        cases same
        exact latestBlockSlotSearch_of_run _ slot rfl before fits atMost run stop

end EthLib.Consensus
