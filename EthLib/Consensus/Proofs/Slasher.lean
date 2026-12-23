module

public import EthLib.Consensus.Slasher
public import EthLib.Consensus.Proofs.Transition.Block
import Batteries.Data.UInt

/-!
# Proofs: what a slasher finds among the recorded votes of one validator

A slasher reports a new vote exactly when it is slashable with a recorded vote, in one order.

The one exception is a double vote with two different data of one root.

A window of recent epochs loses the votes before it that surround a new vote or double it.

Stored spans agree with the list surround checks on their kept votes, for a source in the window.

The spans follow the min-max surround design of [eth2-surround], with 64-bit distances.

[eth2-surround]: https://github.com/protolambda/eth2-surround/blob/58c6a9dacc49e243a42e6c698553a4b824f593d9/README.md#min-max-surround
-/

@[expose] public section

namespace EthLib.Consensus.Slasher

/-- Some item of a list of epochs is below a bound exactly when its least item is. -/
private theorem min?_any_lt_iff {epochs : List Epoch} {bound : Epoch} :
    (epochs.min?.any fun least => least < bound) = true ↔ ∃ epoch ∈ epochs, epoch < bound := by
  cases epochs with
  | nil => simp
  | cons head tail =>
    rw [List.min?_cons']
    simp only [Option.any_some, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    induction tail generalizing head with
    | nil => simp
    | cons next rest ih =>
      -- The lesser of two epochs is below a bound exactly when one of them is.
      have lesser : min head next < bound ↔ head < bound ∨ next < bound := by
        rw [UInt64.min_def]
        split <;> rename_i order <;> rw [UInt64.le_iff_toNat_le] at order <;>
          simp only [UInt64.lt_iff_toNat_lt] <;> omega
      simp only [List.foldl_cons, ih, List.mem_cons, exists_eq_or_imp, lesser, or_assoc]

/-- Some item of a list of epochs is above a bound exactly when its greatest item is. -/
private theorem max?_any_gt_iff {epochs : List Epoch} {bound : Epoch} :
    (epochs.max?.any fun greatest => bound < greatest) = true ↔
      ∃ epoch ∈ epochs, bound < epoch := by
  cases epochs with
  | nil => simp
  | cons head tail =>
    rw [List.max?_cons']
    simp only [Option.any_some, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    induction tail generalizing head with
    | nil => simp
    | cons next rest ih =>
      -- The greater of two epochs is above a bound exactly when one of them is.
      have greater : bound < max head next ↔ bound < head ∨ bound < next := by
        rw [UInt64.max_def]
        split <;> rename_i order <;> rw [UInt64.le_iff_toNat_le] at order <;>
          simp only [UInt64.lt_iff_toNat_lt] <;> omega
      simp only [List.foldl_cons, ih, List.mem_cons, exists_eq_or_imp, greater, or_assoc]

/-- The least span at the source of a new vote finds the recorded votes inside it. -/
theorem surroundsRecorded_iff {votes : List AttestationData} {data : AttestationData} :
    surroundsRecorded votes data = true ↔
      ∃ vote ∈ votes, data.source.epoch < vote.source.epoch ∧
        vote.target.epoch < data.target.epoch := by
  simp only [surroundsRecorded, minSpan, min?_any_lt_iff, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨-, ⟨vote, ⟨member, source⟩, rfl⟩, target⟩
    exact ⟨vote, member, source, target⟩
  · rintro ⟨vote, member, source, target⟩
    exact ⟨_, ⟨vote, ⟨member, source⟩, rfl⟩, target⟩

/-- The greatest span at the source of a new vote finds the recorded votes around it. -/
theorem surroundedByRecorded_iff {votes : List AttestationData} {data : AttestationData} :
    surroundedByRecorded votes data = true ↔
      ∃ vote ∈ votes, vote.source.epoch < data.source.epoch ∧
        data.target.epoch < vote.target.epoch := by
  simp only [surroundedByRecorded, maxSpan, max?_any_gt_iff, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨-, ⟨vote, ⟨member, source⟩, rfl⟩, target⟩
    exact ⟨vote, member, source, target⟩
  · rintro ⟨vote, member, source, target⟩
    exact ⟨_, ⟨vote, ⟨member, source⟩, rfl⟩, target⟩

/-- The check of double votes finds a recorded vote of one target epoch and another root. -/
theorem doubleVoteRecorded_iff {root : AttestationData → Root} {votes : List AttestationData}
    {data : AttestationData} :
    doubleVoteRecorded root votes data = true ↔
      ∃ vote ∈ votes, vote.target.epoch = data.target.epoch ∧ root vote ≠ root data := by
  simp [doubleVoteRecorded]

/-- A slasher reports a new vote only when it is slashable with a recorded vote, in one order. -/
theorem exists_isSlashableAttestationData_of_slashableWithRecorded
    {root : AttestationData → Root} {votes : List AttestationData} {data : AttestationData}
    (reported : slashableWithRecorded root votes data = true) :
    ∃ vote ∈ votes, isSlashableAttestationData data vote = true ∨
      isSlashableAttestationData vote data = true := by
  simp only [slashableWithRecorded, Bool.or_eq_true, doubleVoteRecorded_iff,
    surroundsRecorded_iff, surroundedByRecorded_iff] at reported
  rcases reported with (⟨vote, member, target, roots⟩ | ⟨vote, member, source, target⟩) |
      ⟨vote, member, source, target⟩
  -- Two different roots belong to two different data.
  · have distinct : data ≠ vote := fun same => roots (same ▸ rfl)
    exact ⟨vote, member, .inl (isSlashableAttestationData_of_double distinct target.symm)⟩
  -- The new vote surrounds the recorded one.
  · exact ⟨vote, member, .inl (isSlashableAttestationData_of_surround source target)⟩
  -- The recorded vote surrounds the new one.
  · exact ⟨vote, member, .inr (isSlashableAttestationData_of_surround source target)⟩

/-- A slasher reports a new vote that is slashable with a recorded vote, in either order.

Or the two are different data with one root. -/
theorem slashableWithRecorded_or_root_eq_of_isSlashableAttestationData
    {root : AttestationData → Root} {votes : List AttestationData} {data vote : AttestationData}
    (member : vote ∈ votes)
    (slashable : isSlashableAttestationData data vote = true ∨
      isSlashableAttestationData vote data = true) :
    slashableWithRecorded root votes data = true ∨ (vote ≠ data ∧ root vote = root data) := by
  simp only [slashableWithRecorded, Bool.or_eq_true, doubleVoteRecorded_iff,
    surroundsRecorded_iff, surroundedByRecorded_iff]
  simp only [isSlashableAttestationData, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, decide_eq_true_eq] at slashable
  rcases slashable with (⟨distinct, target⟩ | ⟨source, target⟩) |
      (⟨distinct, target⟩ | ⟨source, target⟩)
  -- A double vote is found unless the two roots agree.
  · by_cases roots : root vote = root data
    · exact .inr ⟨Ne.symm distinct, roots⟩
    · exact .inl (.inl (.inl ⟨vote, member, target.symm, roots⟩))
  -- The new vote surrounds the recorded one.
  · exact .inl (.inl (.inr ⟨vote, member, source, target⟩))
  · by_cases roots : root vote = root data
    · exact .inr ⟨distinct, roots⟩
    · exact .inl (.inl (.inl ⟨vote, member, target, roots⟩))
  -- The recorded vote surrounds the new one.
  · exact .inl (.inr ⟨vote, member, source, target⟩)

/-- Recording a vote sets the least span before its source to at most its target. -/
theorem minSpan_cons {vote : AttestationData} {votes : List AttestationData} {epoch : Epoch} :
    minSpan (vote :: votes) epoch =
      if epoch < vote.source.epoch then
        some ((minSpan votes epoch).elim vote.target.epoch (min vote.target.epoch))
      else minSpan votes epoch := by
  unfold minSpan
  by_cases after : epoch < vote.source.epoch
  · simp [after, List.min?_cons]
  · simp [after]

/-- Recording a vote sets the greatest span after its source to at least its target. -/
theorem maxSpan_cons {vote : AttestationData} {votes : List AttestationData} {epoch : Epoch} :
    maxSpan (vote :: votes) epoch =
      if vote.source.epoch < epoch then
        some ((maxSpan votes epoch).elim vote.target.epoch (max vote.target.epoch))
      else maxSpan votes epoch := by
  unfold maxSpan
  by_cases before : vote.source.epoch < epoch
  · simp [before, List.max?_cons]
  · simp [before]

/-- A window loses no recorded vote that a new vote in it surrounds. -/
theorem surroundsRecorded_recent {first : Epoch} {votes : List AttestationData}
    {data : AttestationData} (inside : first ≤ data.source.epoch) :
    surroundsRecorded (recent first votes) data = surroundsRecorded votes data := by
  rw [Bool.eq_iff_iff, surroundsRecorded_iff, surroundsRecorded_iff]
  simp only [recent, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨vote, ⟨member, -⟩, source, target⟩
    exact ⟨vote, member, source, target⟩
  -- A recorded vote inside the new one has its source after that of the new vote.
  · rintro ⟨vote, member, source, target⟩
    exact ⟨vote, ⟨member, UInt64.le_trans inside (UInt64.le_of_lt source)⟩, source, target⟩

/-- A window finds only the recorded votes in it that surround a new vote. -/
theorem surroundedByRecorded_recent_iff {first : Epoch} {votes : List AttestationData}
    {data : AttestationData} :
    surroundedByRecorded (recent first votes) data = true ↔
      ∃ vote ∈ votes, first ≤ vote.source.epoch ∧ vote.source.epoch < data.source.epoch ∧
        data.target.epoch < vote.target.epoch := by
  simp [surroundedByRecorded_iff, recent, and_assoc]

/-- A window finds only the recorded votes in it that are double votes with a new vote. -/
theorem doubleVoteRecorded_recent_iff {root : AttestationData → Root} {first : Epoch}
    {votes : List AttestationData} {data : AttestationData} :
    doubleVoteRecorded root (recent first votes) data = true ↔
      ∃ vote ∈ votes, first ≤ vote.source.epoch ∧ vote.target.epoch = data.target.epoch ∧
        root vote ≠ root data := by
  simp [doubleVoteRecorded_iff, recent, and_assoc]

/-- The spans that a slasher stores for one validator, over a window of epochs.

Each holds, at each epoch of the window, the distance from that epoch to one target, if any. -/
structure Spans (window : Nat) where
  -- The design also suggests 16-bit distances and compression, which these leave out.
  /-- The first epoch of the window. -/
  first : Epoch
  /-- Once votes are recorded, the distance to the least target of those with a later source. -/
  minDistances : Vector (Option UInt64) window
  /-- Once votes are recorded, the distance to the greatest target of those around the epoch. -/
  maxDistances : Vector (Option UInt64) window

namespace Spans

variable {window : Nat}

/-- The spans of no recorded vote, over a window from its first epoch. -/
def empty (first : Epoch) : Spans window :=
  { first, minDistances := .replicate window none, maxDistances := .replicate window none }

/-- The epoch at a position of the window.

It wraps past `2^64 - 1`, at a position that no epoch of the window reaches. -/
def epochAt (spans : Spans window) (position : Fin window) : Epoch :=
  spans.first + position.val.toUInt64

/-- The position of an epoch in the window, if the window holds it. -/
def position? (spans : Spans window) (epoch : Epoch) : Option (Fin window) :=
  if inside : spans.first ≤ epoch ∧ (epoch - spans.first).toNat < window then
    some ⟨(epoch - spans.first).toNat, inside.2⟩
  else none

/-- Record a vote in the spans. -/
def record (spans : Spans window) (vote : AttestationData) : Spans window :=
  -- This follows the min-max surround design of the module header, as plain vectors.
  --
  -- A vote whose source is before the window is not recorded, as in the window of the list rule.
  --
  -- Nor is a vote whose source is after its target: the design assumes a source before the target.
  --
  -- A vote with its source at its target is recorded, as a vote of epoch 0 has.
  if spans.first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch then
    { spans with
      -- Before the source, the least target falls to the target of the vote.
      minDistances := Vector.ofFn fun position =>
        if spans.epochAt position < vote.source.epoch then
          some ((spans.minDistances[position]).elim
            (vote.target.epoch - spans.epochAt position)
            (min (vote.target.epoch - spans.epochAt position)))
        else spans.minDistances[position]
      -- Strictly between the source and the target, the greatest target rises to it.
      maxDistances := Vector.ofFn fun position =>
        if vote.source.epoch < spans.epochAt position ∧
            spans.epochAt position < vote.target.epoch then
          some ((spans.maxDistances[position]).elim
            (vote.target.epoch - spans.epochAt position)
            (max (vote.target.epoch - spans.epochAt position)))
        else spans.maxDistances[position] }
  else spans

/-- The stored least target at an epoch, if the window holds the epoch. -/
def minTarget (spans : Spans window) (epoch : Epoch) : Option Epoch := do
  let position ← spans.position? epoch
  let distance ← spans.minDistances[position]
  pure (epoch + distance)

/-- The stored greatest target at an epoch, if the window holds the epoch. -/
def maxTarget (spans : Spans window) (epoch : Epoch) : Option Epoch := do
  let position ← spans.position? epoch
  let distance ← spans.maxDistances[position]
  pure (epoch + distance)

/-- Whether a new vote surrounds a recorded vote, read from the stored least target. -/
def surrounds (spans : Spans window) (data : AttestationData) : Bool :=
  -- A vote whose source is after its target is rejected: the design assumes a source before it.
  decide (data.source.epoch ≤ data.target.epoch) &&
    (spans.minTarget data.source.epoch).any fun target => target < data.target.epoch

/-- Whether a recorded vote surrounds a new vote, read from the stored greatest target. -/
def surroundedBy (spans : Spans window) (data : AttestationData) : Bool :=
  decide (data.source.epoch ≤ data.target.epoch) &&
    (spans.maxTarget data.source.epoch).any fun target => data.target.epoch < target

/-- The votes that spans keep: source not before the first epoch of the window, at most target. -/
def kept (first : Epoch) (votes : List AttestationData) : List AttestationData :=
  recent first (votes.filter fun vote => vote.source.epoch ≤ vote.target.epoch)

/-- The spans of a list of votes, recorded from the last one to the first. -/
def recordAll (first : Epoch) (votes : List AttestationData) : Spans window :=
  votes.foldr (fun vote spans => spans.record vote) (empty first)

/-- Recording keeps the first epoch of the window. -/
theorem first_record {spans : Spans window} {vote : AttestationData} :
    (spans.record vote).first = spans.first := by
  unfold record
  split <;> rfl

/-- The spans of a list keep the first epoch of the window. -/
theorem first_recordAll {first : Epoch} {votes : List AttestationData} :
    (recordAll first votes : Spans window).first = first := by
  induction votes with
  | nil => rfl
  | cons vote votes ih => exact first_record.trans ih

/-- A vote in the window with source at most target joins the kept votes; any other is left out. -/
private theorem kept_cons {first : Epoch} {vote : AttestationData} {votes : List AttestationData} :
    kept first (vote :: votes) =
      if first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch then
        vote :: kept first votes
      else kept first votes := by
  unfold kept recent
  by_cases ordered : vote.source.epoch ≤ vote.target.epoch <;>
    by_cases inside : first ≤ vote.source.epoch <;> simp [ordered, inside]

/-- Two distances from one epoch at most both targets compare as the targets do. -/
private theorem min_sub {a b e : UInt64} (ha : e ≤ a) (hb : e ≤ b) :
    min (a - e) (b - e) = min a b - e := by
  have sa := UInt64.toNat_sub_of_le a e ha
  have sb := UInt64.toNat_sub_of_le b e hb
  rw [UInt64.le_iff_toNat_le] at ha hb
  rw [UInt64.min_def, UInt64.min_def]
  split <;> split <;> rename_i x y <;> simp only [UInt64.le_iff_toNat_le, sa, sb] at x y <;>
    (try rfl) <;> apply UInt64.toNat_inj.mp <;> simp only [sa, sb] <;> omega

/-- The greater of two distances from one epoch is the distance to the greater target. -/
private theorem max_sub {a b e : UInt64} (ha : e ≤ a) (hb : e ≤ b) :
    max (a - e) (b - e) = max a b - e := by
  have sa := UInt64.toNat_sub_of_le a e ha
  have sb := UInt64.toNat_sub_of_le b e hb
  rw [UInt64.le_iff_toNat_le] at ha hb
  rw [UInt64.max_def, UInt64.max_def]
  split <;> split <;> rename_i x y <;> simp only [UInt64.le_iff_toNat_le, sa, sb] at x y <;>
    (try rfl) <;> apply UInt64.toNat_inj.mp <;> simp only [sa, sb] <;> omega

/-- The least span of votes with source at most target lies after its epoch. -/
private theorem lt_of_minSpan {votes : List AttestationData} {epoch target : Epoch}
    (ordered : ∀ vote ∈ votes, vote.source.epoch ≤ vote.target.epoch)
    (found : minSpan votes epoch = some target) : epoch < target := by
  obtain ⟨vote, ⟨member, after⟩, rfl⟩ := by
    simpa [List.mem_map, List.mem_filter] using List.min?_mem found
  exact UInt64.lt_of_lt_of_le after (ordered vote member)

/-- The greatest span of votes whose target is after its epoch lies after it. -/
private theorem lt_of_maxSpan {votes : List AttestationData} {epoch target : Epoch}
    (found : maxSpan (votes.filter fun vote => epoch < vote.target.epoch) epoch = some target) :
    epoch < target := by
  have member := List.max?_mem found
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at member
  obtain ⟨vote, ⟨⟨-, reaches⟩, -⟩, rfl⟩ := member
  exact reaches

/-- The kept votes have their source at most their target. -/
private theorem ordered_kept {first : Epoch} {votes : List AttestationData} :
    ∀ vote ∈ kept first votes, vote.source.epoch ≤ vote.target.epoch := by
  intro vote member
  simp only [kept, recent, List.mem_filter, decide_eq_true_eq] at member
  exact member.1.2

/-- Recording a vote adds it to the front of the list of the spans. -/
theorem recordAll_cons {first : Epoch} {vote : AttestationData} {votes : List AttestationData} :
    (recordAll first (vote :: votes) : Spans window) = (recordAll first votes).record vote :=
  rfl

/-- Recording a vote lowers the least distance before its source, if it records the vote. -/
theorem minDistances_record {spans : Spans window} {vote : AttestationData}
    -- A position of the window.
    (position : Fin window) :
    -- After the vote is recorded, the least distance at the position is as follows.
    (spans.record vote).minDistances[position] =
      -- The source of the vote is not before the window, and is at most its target.
      if (spans.first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch) ∧
          -- The epoch of the position is strictly before the source.
          spans.epochAt position < vote.source.epoch then
        -- Then the distance from the position to the target, or the lesser of it and the old one.
        some ((spans.minDistances[position]).elim
          (vote.target.epoch - spans.epochAt position)
          (min (vote.target.epoch - spans.epochAt position)))
      -- Otherwise the distance stays.
      else spans.minDistances[position] := by
  unfold record
  by_cases recorded : spans.first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch
  · simp [recorded]
  · simp [recorded]

/-- Recording a vote raises the greatest distance strictly between its source and its target. -/
theorem maxDistances_record {spans : Spans window} {vote : AttestationData}
    -- A position of the window.
    (position : Fin window) :
    -- After the vote is recorded, the greatest distance at the position is as follows.
    (spans.record vote).maxDistances[position] =
      -- The source of the vote is not before the window, and is at most its target.
      if (spans.first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch) ∧
          -- The epoch of the position is strictly after the source.
          vote.source.epoch < spans.epochAt position ∧
          -- The epoch of the position is strictly before the target.
          spans.epochAt position < vote.target.epoch then
        -- Then the distance from the position to the target, or the greater of it and the old one.
        some ((spans.maxDistances[position]).elim
          (vote.target.epoch - spans.epochAt position)
          (max (vote.target.epoch - spans.epochAt position)))
      -- Otherwise the distance stays.
      else spans.maxDistances[position] := by
  unfold record
  by_cases recorded : spans.first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch
  · simp [recorded]
  · simp [recorded]

/-- At each position, the stored least distance is the distance to the least span of kept votes.

The epoch of a position is the first epoch plus the position, modulo `2^64`. -/
theorem minDistances_recordAll {first : Epoch} {votes : List AttestationData}
    (position : Fin window) :
    (recordAll first votes : Spans window).minDistances[position] =
      (minSpan (kept first votes) (first + position.val.toUInt64)).map
        (· - (first + position.val.toUInt64)) := by
  induction votes with
  | nil => simp [recordAll, empty, kept, recent, minSpan]
  | cons vote votes ih =>
    rw [recordAll_cons, minDistances_record, kept_cons, epochAt, first_recordAll, ih]
    by_cases recorded : first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch
    · simp only [recorded, true_and, ↓reduceIte, minSpan_cons]
      by_cases before : first + position.val.toUInt64 < vote.source.epoch
      · simp only [before, ↓reduceIte]
        cases found : minSpan (kept first votes) (first + position.val.toUInt64) with
        | none => rfl
        | some target =>
          simp only [Option.elim, Option.map_some, Option.some.injEq]
          exact min_sub (UInt64.le_of_lt (UInt64.lt_of_lt_of_le before recorded.2))
            (UInt64.le_of_lt (lt_of_minSpan ordered_kept found))
      · simp only [before, ↓reduceIte]
    · simp only [recorded, false_and, ↓reduceIte]

/-- At each position, the stored greatest distance is the distance to the greatest span.

That span is over the kept votes whose target is after the epoch of the position.

The epoch of a position is the first epoch plus the position, modulo `2^64`. -/
theorem maxDistances_recordAll {first : Epoch} {votes : List AttestationData}
    (position : Fin window) :
    (recordAll first votes : Spans window).maxDistances[position] =
      (maxSpan ((kept first votes).filter fun vote =>
          first + position.val.toUInt64 < vote.target.epoch)
        (first + position.val.toUInt64)).map (· - (first + position.val.toUInt64)) := by
  induction votes with
  | nil => simp [recordAll, empty, kept, recent, maxSpan]
  | cons vote votes ih =>
    rw [recordAll_cons, maxDistances_record, kept_cons, epochAt, first_recordAll, ih]
    by_cases recorded : first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch
    · simp only [recorded, true_and, ↓reduceIte, List.filter_cons]
      by_cases reaches : first + position.val.toUInt64 < vote.target.epoch
      · simp only [reaches, decide_true, ↓reduceIte, and_true, maxSpan_cons]
        by_cases after : vote.source.epoch < first + position.val.toUInt64
        · simp only [after, ↓reduceIte]
          cases found : maxSpan ((kept first votes).filter fun vote =>
              first + position.val.toUInt64 < vote.target.epoch)
              (first + position.val.toUInt64) with
          | none => rfl
          | some target =>
            simp only [Option.elim, Option.map_some, Option.some.injEq]
            exact max_sub (UInt64.le_of_lt reaches) (UInt64.le_of_lt (lt_of_maxSpan found))
        · simp only [after, ↓reduceIte]
      · simp only [reaches, decide_false, and_false, ↓reduceIte, Bool.false_eq_true]
    · simp only [recorded, false_and, ↓reduceIte]

/-- The first epoch of a window plus the offset of an epoch from it is that epoch. -/
private theorem add_toUInt64_sub (first epoch : Epoch) :
    first + (epoch - first).toNat.toUInt64 = epoch := by
  rw [Nat.toUInt64_eq, UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]

/-- At an epoch of the window, the stored least target is the least span of the kept votes. -/
theorem minTarget_recordAll {first epoch : Epoch} {votes : List AttestationData}
    (inside : first ≤ epoch ∧ (epoch - first).toNat < window) :
    (recordAll first votes : Spans window).minTarget epoch = minSpan (kept first votes) epoch := by
  have at_epoch := add_toUInt64_sub first epoch
  simp only [minTarget, position?, first_recordAll, inside, and_self, ↓reduceDIte,
    minDistances_recordAll]
  dsimp only [bind, Option.bind, pure]
  rw [at_epoch]
  cases minSpan (kept first votes) epoch with
  | none => rfl
  | some target =>
    dsimp only [Option.map]
    rw [UInt64.add_comm, UInt64.sub_add_cancel]

/-- At an epoch of the window, the stored greatest target is the greatest span.

That span is over the kept votes whose target is after the epoch. -/
theorem maxTarget_recordAll {first epoch : Epoch} {votes : List AttestationData}
    (inside : first ≤ epoch ∧ (epoch - first).toNat < window) :
    (recordAll first votes : Spans window).maxTarget epoch =
      maxSpan ((kept first votes).filter fun vote => epoch < vote.target.epoch) epoch := by
  have at_epoch := add_toUInt64_sub first epoch
  simp only [maxTarget, position?, first_recordAll, inside, and_self, ↓reduceDIte,
    maxDistances_recordAll]
  dsimp only [bind, Option.bind, pure]
  rw [at_epoch]
  cases maxSpan ((kept first votes).filter fun vote => epoch < vote.target.epoch) epoch with
  | none => rfl
  | some target =>
    dsimp only [Option.map]
    rw [UInt64.add_comm, UInt64.sub_add_cancel]

/-- In the window, a stored least target gives one at most it at each earlier epoch. -/
theorem exists_minTarget_le_of_le {first earlier later laterTarget : Epoch}
    {votes : List AttestationData}
    -- The earlier epoch is not before the window.
    (notBeforeWindow : first ≤ earlier)
    -- The earlier epoch is at most the later one.
    (ordered : earlier ≤ later)
    -- The later epoch stores a least target.
    (stored : (recordAll first votes : Spans window).minTarget later = some laterTarget) :
    -- The earlier epoch stores a least target too, at most the one at the later epoch.
    ∃ earlierTarget,
      (recordAll first votes : Spans window).minTarget earlier = some earlierTarget ∧
        earlierTarget ≤ laterTarget := by
  -- A successful read puts the later epoch in the window.
  by_cases inside : first ≤ later ∧ (later - first).toNat < window
  case neg => simp [minTarget, position?, first_recordAll, inside] at stored
  have offset : (earlier - first).toNat ≤ (later - first).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ notBeforeWindow, UInt64.toNat_sub_of_le _ _ inside.1]
    exact Nat.sub_le_sub_right (UInt64.le_iff_toNat_le.mp ordered) _
  rw [minTarget_recordAll inside] at stored
  rw [minTarget_recordAll ⟨notBeforeWindow, Nat.lt_of_le_of_lt offset inside.2⟩, minSpan]
  -- The vote that gives the least target at the later epoch also has its source after the earlier.
  refine ⟨_, List.min?_eq_some_min (List.ne_nil_of_mem ?mem), List.min_le_of_mem ?mem⟩
  have member := List.min?_mem stored
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at member ⊢
  obtain ⟨vote, ⟨keptVote, source⟩, target⟩ := member
  exact ⟨vote, ⟨keptVote, UInt64.lt_of_le_of_lt ordered source⟩, target⟩

/-- In the window, a stored greatest target gives one at least it at each later epoch before it. -/
theorem exists_le_maxTarget_of_le_of_lt {first earlier later earlierTarget : Epoch}
    {votes : List AttestationData}
    -- The earlier epoch is at most the later one.
    (ordered : earlier ≤ later)
    -- The later epoch is not past the window.
    (notPastWindow : (later - first).toNat < window)
    -- The earlier epoch stores a greatest target.
    (stored : (recordAll first votes : Spans window).maxTarget earlier = some earlierTarget)
    -- The later epoch is before that target.
    (beforeTarget : later < earlierTarget) :
    -- The later epoch stores a greatest target too, at least the one at the earlier epoch.
    ∃ laterTarget,
      (recordAll first votes : Spans window).maxTarget later = some laterTarget ∧
        earlierTarget ≤ laterTarget := by
  -- A successful read puts the earlier epoch in the window.
  by_cases inside : first ≤ earlier ∧ (earlier - first).toNat < window
  case neg => simp [maxTarget, position?, first_recordAll, inside] at stored
  rw [maxTarget_recordAll inside] at stored
  rw [maxTarget_recordAll ⟨UInt64.le_trans inside.1 ordered, notPastWindow⟩, maxSpan]
  -- The vote that gives the greatest target at the earlier epoch spans the later one.
  refine ⟨_, List.max?_eq_some_max (List.ne_nil_of_mem ?mem), List.le_max_of_mem ?mem⟩
  have member := List.max?_mem stored
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at member ⊢
  obtain ⟨vote, ⟨⟨keptVote, -⟩, source⟩, rfl⟩ := member
  exact ⟨vote, ⟨⟨keptVote, beforeTarget⟩, UInt64.lt_of_lt_of_le source ordered⟩, rfl⟩

/-- The stored check reports a new vote from the window exactly when the least span does.

The span is over the kept votes. -/
theorem surrounds_recordAll {first : Epoch} {votes : List AttestationData}
    {data : AttestationData}
    (inside : first ≤ data.source.epoch ∧ (data.source.epoch - first).toNat < window) :
    (recordAll first votes : Spans window).surrounds data =
      surroundsRecorded (kept first votes) data := by
  simp only [surrounds, surroundsRecorded, minTarget_recordAll inside]
  by_cases ordered : data.source.epoch ≤ data.target.epoch
  · simp only [ordered, decide_true, Bool.true_and]
  -- A kept vote after the new source has its target after it, so not before the new target.
  · simp only [ordered, decide_false, Bool.false_and]
    cases found : minSpan (kept first votes) data.source.epoch with
    | none => rfl
    | some target =>
      have after := lt_of_minSpan ordered_kept found
      simp only [Option.any_some]
      exact (decide_eq_false (UInt64.not_lt.mpr (UInt64.le_of_lt
        (UInt64.lt_of_lt_of_le (UInt64.not_le.mp ordered) (UInt64.le_of_lt after))))).symm

/-- The stored check reports a new vote from the window exactly when the greatest span does.

The new vote has its source at most its target, and the span is over the kept votes. -/
theorem surroundedBy_recordAll {first : Epoch} {votes : List AttestationData}
    {data : AttestationData}
    (inside : first ≤ data.source.epoch ∧ (data.source.epoch - first).toNat < window)
    (ordered : data.source.epoch ≤ data.target.epoch) :
    (recordAll first votes : Spans window).surroundedBy data =
      surroundedByRecorded (kept first votes) data := by
  simp only [surroundedBy, maxTarget_recordAll inside, ordered, decide_true, Bool.true_and]
  -- A recorded vote around the new one has its target after the new target, so after its source.
  rw [Bool.eq_iff_iff, ← surroundedByRecorded, surroundedByRecorded_iff, surroundedByRecorded_iff]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨vote, ⟨member, -⟩, around⟩
    exact ⟨vote, member, around⟩
  · rintro ⟨vote, member, source, target⟩
    exact ⟨vote, ⟨member, UInt64.lt_of_le_of_lt ordered target⟩, source, target⟩

/-- The stored check of the least span reports nothing for a vote with source after target. -/
theorem surrounds_eq_false_of_lt {spans : Spans window} {data : AttestationData}
    (backward : data.target.epoch < data.source.epoch) : spans.surrounds data = false := by
  simp [surrounds, UInt64.not_le.mpr backward]

/-- The stored check of the greatest span reports nothing for a vote with source after target. -/
theorem surroundedBy_eq_false_of_lt {spans : Spans window} {data : AttestationData}
    (backward : data.target.epoch < data.source.epoch) : spans.surroundedBy data = false := by
  simp [surroundedBy, UInt64.not_le.mpr backward]

/-- The stored check of the least span reports nothing for a vote whose source is outside. -/
theorem surrounds_eq_false_of_outside {spans : Spans window} {data : AttestationData}
    (outside : ¬(spans.first ≤ data.source.epoch ∧
      (data.source.epoch - spans.first).toNat < window)) :
    spans.surrounds data = false := by
  simp [surrounds, minTarget, position?, outside]

/-- The stored check of the greatest span reports nothing for a vote whose source is outside. -/
theorem surroundedBy_eq_false_of_outside {spans : Spans window} {data : AttestationData}
    (outside : ¬(spans.first ≤ data.source.epoch ∧
      (data.source.epoch - spans.first).toNat < window)) :
    spans.surroundedBy data = false := by
  simp [surroundedBy, maxTarget, position?, outside]

/-- Recording leaves the spans unchanged for a vote before the window or after its target. -/
theorem record_eq_self {spans : Spans window} {vote : AttestationData}
    (skipped : ¬(spans.first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch)) :
    spans.record vote = spans := by
  simp [record, skipped]

/-- Folding an optional distance into the lesser of two gives one result in either order. -/
private theorem elim_min_comm (x : Option UInt64) (a b : UInt64) :
    min b (x.elim a (min a)) = min a (x.elim b (min b)) := by
  cases x <;> simp only [Option.elim] <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_min] <;> omega

/-- Folding an optional distance into the greater of two gives one result in either order. -/
private theorem elim_max_comm (x : Option UInt64) (a b : UInt64) :
    max b (x.elim a (max a)) = max a (x.elim b (max b)) := by
  cases x <;> simp only [Option.elim] <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_max] <;> omega

/-- Folding an optional distance into the lesser of it and one value twice changes nothing. -/
private theorem elim_min_self (x : Option UInt64) (a : UInt64) :
    min a (x.elim a (min a)) = x.elim a (min a) := by
  cases x <;> simp only [Option.elim] <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_min] <;> omega

/-- Folding an optional distance into the greater of it and one value twice changes nothing. -/
private theorem elim_max_self (x : Option UInt64) (a : UInt64) :
    max a (x.elim a (max a)) = x.elim a (max a) := by
  cases x <;> simp only [Option.elim] <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_max] <;> omega

/-- Two spans are equal when their first epochs and all their stored distances agree. -/
private theorem ext_of_getElem {s t : Spans window} (sameFirst : s.first = t.first)
    (sameMin : ∀ position : Fin window, s.minDistances[position] = t.minDistances[position])
    (sameMax : ∀ position : Fin window, s.maxDistances[position] = t.maxDistances[position]) :
    s = t := by
  cases s; cases t; cases sameFirst
  congr 1
  · exact Vector.ext fun i hi => sameMin ⟨i, hi⟩
  · exact Vector.ext fun i hi => sameMax ⟨i, hi⟩

/-- Recording two votes in either order gives the same stored spans. -/
theorem record_comm (spans : Spans window) (vote₁ vote₂ : AttestationData) :
    (spans.record vote₁).record vote₂ = (spans.record vote₂).record vote₁ := by
  by_cases inOne : spans.first ≤ vote₁.source.epoch ∧ vote₁.source.epoch ≤ vote₁.target.epoch
  · by_cases inTwo : spans.first ≤ vote₂.source.epoch ∧ vote₂.source.epoch ≤ vote₂.target.epoch
    · apply ext_of_getElem
      · simp only [first_record]
      · intro position
        rw [minDistances_record, minDistances_record, minDistances_record, minDistances_record]
        simp only [first_record, epochAt]
        by_cases hitOne : spans.first + position.val.toUInt64 < vote₁.source.epoch <;>
          by_cases hitTwo : spans.first + position.val.toUInt64 < vote₂.source.epoch <;>
          simp [inOne, inTwo, hitOne, hitTwo, elim_min_comm]
      · intro position
        rw [maxDistances_record, maxDistances_record, maxDistances_record, maxDistances_record]
        simp only [first_record, epochAt]
        by_cases hitOne : vote₁.source.epoch < spans.first + position.val.toUInt64 ∧
            spans.first + position.val.toUInt64 < vote₁.target.epoch <;>
          by_cases hitTwo : vote₂.source.epoch < spans.first + position.val.toUInt64 ∧
            spans.first + position.val.toUInt64 < vote₂.target.epoch <;>
          simp [inOne, inTwo, hitOne, hitTwo, elim_max_comm]
    -- Recording skips the second vote, before or after the first.
    · rw [record_eq_self (by rwa [first_record]), record_eq_self inTwo]
  -- Recording skips the first vote, before or after the second.
  · rw [record_eq_self (spans := spans.record vote₂) (by rwa [first_record]),
      record_eq_self inOne]

/-- Recording one vote twice gives the same stored spans as recording it once. -/
theorem record_record_self (spans : Spans window) (vote : AttestationData) :
    (spans.record vote).record vote = spans.record vote := by
  by_cases inside : spans.first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch
  · apply ext_of_getElem
    · simp only [first_record]
    · intro position
      simp only [minDistances_record, first_record, epochAt]
      by_cases hit : spans.first + position.val.toUInt64 < vote.source.epoch <;>
        simp [inside, hit, elim_min_self]
    · intro position
      simp only [maxDistances_record, first_record, epochAt]
      by_cases hit : vote.source.epoch < spans.first + position.val.toUInt64 ∧
          spans.first + position.val.toUInt64 < vote.target.epoch <;>
        simp [inside, hit, elim_max_self]
  · rw [record_eq_self inside, record_eq_self inside]

/-- From one first epoch, recording a list of votes in any order gives the same stored spans. -/
private theorem recordAll_perm {first : Epoch} {votes votes' : List AttestationData}
    (perm : votes.Perm votes') :
    (recordAll first votes : Spans window) = recordAll first votes' :=
  perm.foldr_eq' (fun _ _ _ _ _ => record_comm _ _ _) _

/-- Recording a vote that a list already holds leaves the spans of the list unchanged. -/
private theorem recordAll_cons_of_mem {first : Epoch} {vote : AttestationData}
    {votes : List AttestationData} (member : vote ∈ votes) :
    (recordAll first (vote :: votes) : Spans window) = recordAll first votes := by
  have perm := List.perm_cons_erase member
  rw [recordAll_perm (perm.cons vote), recordAll_perm perm, recordAll_cons, recordAll_cons,
    record_record_self]

/-- Recording votes that a list already holds leaves the spans of the list unchanged. -/
private theorem recordAll_append_of_subset {first : Epoch} {votes votes' : List AttestationData}
    (sub : ∀ vote ∈ votes', vote ∈ votes) :
    (recordAll first (votes' ++ votes) : Spans window) = recordAll first votes := by
  induction votes' with
  | nil => rfl
  | cons vote rest ih =>
    rw [List.cons_append, recordAll_cons, ih fun other member => sub other (.tail _ member),
      ← recordAll_cons, recordAll_cons_of_mem (sub vote (.head _))]

/-- From one first epoch, two lists that hold the same votes give the same stored spans.

So neither the order of the votes nor a vote recorded twice changes them. -/
theorem recordAll_eq_of_mem_iff {first : Epoch} {votes votes' : List AttestationData}
    (same : ∀ vote, vote ∈ votes ↔ vote ∈ votes') :
    (recordAll first votes : Spans window) = recordAll first votes' :=
  (recordAll_append_of_subset fun vote member => (same vote).mpr member).symm.trans <|
    (recordAll_perm List.perm_append_comm).trans
      (recordAll_append_of_subset fun vote member => (same vote).mp member)

end Spans

end EthLib.Consensus.Slasher
