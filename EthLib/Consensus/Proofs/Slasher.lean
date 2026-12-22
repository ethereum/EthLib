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


/-- Least target read at the start epoch of a two-epoch window. -/
def leftMin (votes : List AttestationData) (start : Epoch) : Option Epoch :=
  (recordAll start votes : Spans 2).minTarget start

/-- Greatest target read one epoch after the start of a two-epoch window. -/
def rightMax (votes : List AttestationData) (start : Epoch) : Option Epoch :=
  (recordAll start votes : Spans 2).maxTarget (start + 1)

/-- Drop targets that end by `next`, then keep the larger survivor. -/
def advanceMax (next : Epoch) (old fresh : Option Epoch) : Option Epoch :=
  (([old, fresh].filterMap id).filter fun t => next < t).max?

/-- Sweep the greatest crossing target forward from `first` for `steps` epochs. -/
def sweepMax (samples : Epoch → Option Epoch) (first : Epoch) (steps : Nat) : Option Epoch :=
  (List.range' first.toNat steps).foldl
    (fun old i => advanceMax (i + 1).toUInt64 old (samples i.toUInt64)) none

/-- Converting a natural number below `2^64` to an epoch keeps its value. -/
private theorem toNat_toUInt64_of_lt {i : Nat} (bound : i < 2 ^ 64) : i.toUInt64.toNat = i :=
  Nat.mod_eq_of_lt bound

/-- Kept least targets equal the two-epoch left read at `max epoch (first - 1)`. -/
private theorem minSpan_kept_eq_leftMin (votes : List AttestationData) (first epoch : Epoch) :
    minSpan (kept first votes) epoch =
      leftMin votes (max epoch.toNat (first.toNat - 1)).toUInt64 := by
  let i := max epoch.toNat (first.toNat - 1)
  have bound : i < 2 ^ 64 := by
    have := first.toNat_lt
    have := epoch.toNat_lt
    unfold i
    omega
  have exact := toNat_toUInt64_of_lt bound
  have inside : i.toUInt64 ≤ i.toUInt64 ∧ (i.toUInt64 - i.toUInt64).toNat < 2 := by
    simp
  unfold leftMin
  rw [minTarget_recordAll inside]
  unfold minSpan kept recent
  simp only [List.filter_filter]
  congr 3
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, exact]
  unfold i at *
  omega

/-- A monotone predicate on the greatest element of a list holds iff some element satisfies it. -/
private theorem exists_max?_and_iff (ts : List Epoch) (p : Epoch → Prop)
    (mono : ∀ a b, a ≤ b → p a → p b) :
    (∃ t, ts.max? = some t ∧ p t) ↔ ∃ t ∈ ts, p t := by
  cases hx : ts.max? with
  | none =>
    have := List.max?_eq_none_iff.mp hx
    simp [this]
  | some t =>
    obtain ⟨mem, greatest⟩ := List.max?_eq_some_iff.mp hx
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun h => ⟨t, mem, h⟩, fun ⟨u, hu, hp⟩ => mono u t (greatest u hu) hp⟩

/-- Two optional epochs agree when they satisfy the same lower-bound tests. -/
private theorem option_eq_of_le_iff (a b : Option Epoch)
    (tests : ∀ z : Epoch, (∃ t, a = some t ∧ z ≤ t) ↔ ∃ t, b = some t ∧ z ≤ t) : a = b := by
  cases a <;> cases b <;> simp at tests ⊢
  case none.some t => exact UInt64.not_lt.mpr (UInt64.le_refl _) (tests t)
  case some.none t => exact UInt64.not_lt.mpr (UInt64.le_refl _) (tests t)
  case some.some t u =>
    exact UInt64.le_antisymm ((tests t).mp (UInt64.le_refl _))
      ((tests u).mpr (UInt64.le_refl _))

/-- Greatest target among kept votes whose source is before `epoch` and target is after `epoch`. -/
private def crossingMax (votes : List AttestationData) (first epoch : Epoch) : Option Epoch :=
  maxSpan ((kept first votes).filter fun v => epoch < v.target.epoch) epoch

/-- A monotone predicate on the greatest crossing target holds iff a crossing vote satisfies it. -/
private theorem exists_crossingMax_and_iff (votes : List AttestationData) (first epoch : Epoch)
    (p : Epoch → Prop) (mono : ∀ a b, a ≤ b → p a → p b) :
    (∃ t, crossingMax votes first epoch = some t ∧ p t) ↔
      ∃ v ∈ votes, first ≤ v.source.epoch ∧ v.source.epoch < epoch ∧
        epoch < v.target.epoch ∧ p v.target.epoch := by
  unfold crossingMax maxSpan
  rw [exists_max?_and_iff _ _ mono]
  simp only [kept, recent, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨v, ⟨⟨⟨⟨mem, _⟩, start⟩, ends⟩, begins⟩, rfl⟩, test⟩
    exact ⟨v, mem, start, begins, ends, test⟩
  · rintro ⟨v, mem, start, begins, ends, test⟩
    have order := UInt64.le_trans (UInt64.le_of_lt begins) (UInt64.le_of_lt ends)
    exact ⟨_, ⟨v, ⟨⟨⟨⟨mem, order⟩, start⟩, ends⟩, begins⟩, rfl⟩, test⟩

/-- No kept vote crosses an epoch at or before `first`. -/
private theorem crossingMax_of_le (votes : List AttestationData) (first epoch : Epoch)
    (le : epoch ≤ first) : crossingMax votes first epoch = none := by
  apply option_eq_of_le_iff
  intro z
  rw [exists_crossingMax_and_iff _ _ _ _ (fun _ _ h e => UInt64.le_trans e h)]
  constructor
  · rintro ⟨v, _, start, begins, _⟩
    exact False.elim (UInt64.not_lt.mpr (UInt64.le_trans le start) begins)
  · rintro ⟨_, eq, _⟩
    contradiction

/-- Lower-bound characterization of one step of the crossing-target sweep. -/
private theorem exists_advanceMax_le_iff (next z : Epoch) (old fresh : Option Epoch) :
    (∃ t, advanceMax next old fresh = some t ∧ z ≤ t) ↔
      (∃ t, old = some t ∧ next < t ∧ z ≤ t) ∨
      (∃ t, fresh = some t ∧ next < t ∧ z ≤ t) := by
  unfold advanceMax
  rw [exists_max?_and_iff _ _ (fun _ _ h e => UInt64.le_trans e h)]
  simp only [List.mem_filter, List.mem_filterMap, List.mem_cons, List.not_mem_nil,
    or_false, id_eq, decide_eq_true_eq, or_and_right, exists_or, exists_eq_left, and_assoc]

/-- The two-epoch right read at `cur` equals the greatest target crossing `cur + 1`. -/
private theorem rightMax_eq_crossingMax (votes : List AttestationData) (cur next : Epoch)
    (adj : next.toNat = cur.toNat + 1) : rightMax votes cur = crossingMax votes cur next := by
  have eq : cur + 1 = next := by
    apply UInt64.toNat_inj.mp
    have bound := next.toNat_lt
    rw [UInt64.toNat_add, adj]
    exact Nat.mod_eq_of_lt (by change cur.toNat + 1 < 2 ^ 64; omega)
  have le : cur ≤ next := UInt64.le_iff_toNat_le.mpr (by omega)
  unfold rightMax crossingMax
  rw [eq, maxTarget_recordAll]
  exact ⟨le, by rw [UInt64.toNat_sub_of_le _ _ le]; omega⟩

/-- One step of the crossing-target recurrence from `cur` to `next = cur + 1`. -/
private theorem crossingMax_step (votes : List AttestationData) (first cur next : Epoch)
    (start : first ≤ cur) (adj : next.toNat = cur.toNat + 1) :
    crossingMax votes first next =
      advanceMax next (crossingMax votes first cur) (rightMax votes cur) := by
  rw [rightMax_eq_crossingMax votes cur next adj]
  apply option_eq_of_le_iff
  intro z
  have mono : ∀ a b : Epoch, a ≤ b → next < a ∧ z ≤ a → next < b ∧ z ≤ b :=
    fun _ _ h e => ⟨UInt64.lt_of_lt_of_le e.1 h, UInt64.le_trans e.2 h⟩
  rw [exists_advanceMax_le_iff,
    exists_crossingMax_and_iff _ _ _ _ (fun _ _ h e => UInt64.le_trans e h),
    exists_crossingMax_and_iff _ _ _ _ mono, exists_crossingMax_and_iff _ _ _ _ mono]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at start ⊢
  constructor
  · rintro ⟨v, mem, kept, beforeNext, ends, test⟩
    by_cases early : v.source.epoch.toNat < cur.toNat
    · exact .inl ⟨v, mem, kept, early, by omega, ends, test⟩
    · exact .inr ⟨v, mem, by omega, beforeNext, ends, ends, test⟩
  · rintro (⟨v, mem, kept, early, _, ends, test⟩ | ⟨v, mem, after, late, _, ends, test⟩)
    · exact ⟨v, mem, kept, by omega, ends, test⟩
    · exact ⟨v, mem, by omega, late, ends, test⟩

/-- Sweeping `steps` epochs from `first` yields the greatest crossing target at `first + steps`. -/
private theorem crossingMax_add_eq_sweepMax (votes : List AttestationData) (first : Epoch)
    (steps : Nat) (bound : first.toNat + steps < 2 ^ 64) :
    crossingMax votes first (first.toNat + steps).toUInt64 =
      sweepMax (rightMax votes) first steps := by
  induction steps with
  | zero =>
    simp only [Nat.add_zero, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    rw [crossingMax_of_le _ _ _ (UInt64.le_refl _)]
    rfl
  | succ steps ih =>
    have prev : first.toNat + steps < 2 ^ 64 := by omega
    have le : first ≤ (first.toNat + steps).toUInt64 := by
      rw [UInt64.le_iff_toNat_le, toNat_toUInt64_of_lt prev]
      omega
    have adj := toNat_toUInt64_of_lt bound
    rw [← Nat.add_assoc] at adj ⊢
    rw [crossingMax_step _ _ _ _ le (by rw [toNat_toUInt64_of_lt prev, adj]), ih prev]
    simp only [sweepMax, List.range'_concat, Nat.one_mul, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

/-- At any epoch, the greatest crossing target equals the sweep of two-epoch right reads. -/
private theorem crossingMax_eq_sweepMax (votes : List AttestationData) (first epoch : Epoch) :
    crossingMax votes first epoch =
      sweepMax (rightMax votes) first (epoch.toNat - first.toNat) := by
  by_cases le : first.toNat ≤ epoch.toNat
  · have cut := Nat.add_sub_of_le le
    have h := crossingMax_add_eq_sweepMax votes first (epoch.toNat - first.toNat)
      (by rw [cut]; exact epoch.toNat_lt)
    rwa [cut, Nat.toUInt64_eq, UInt64.ofNat_toNat] at h
  · have back := Nat.le_of_not_ge le
    rw [crossingMax_of_le _ _ _ (UInt64.le_iff_toNat_le.mpr back), Nat.sub_eq_zero_of_le back]
    rfl

/-- Appending further votes preserves equality of recorded spans. -/
private theorem recordAll_append_congr {xs ys : List AttestationData} {first : Epoch} {n : Nat}
    (same : (recordAll first xs : Spans n) = recordAll first ys)
    (added : List AttestationData) :
    (recordAll first (added ++ xs) : Spans n) = recordAll first (added ++ ys) := by
  unfold recordAll at *
  rw [List.foldr_append, List.foldr_append, same]

/-- Two sweeps over `[first, first + steps)` agree when their samples agree on `[a, b)`. -/
private theorem sweepMax_congr {xs ys : List AttestationData} {a b first : Epoch}
    (hi : ∀ s, a ≤ s → s < b → rightMax xs s = rightMax ys s) (start : a ≤ first)
    (steps : Nat) (finish : first.toNat + steps ≤ b.toNat) :
    sweepMax (rightMax xs) first steps = sweepMax (rightMax ys) first steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    have prev := ih (by omega)
    have h : (first.toNat + steps).toUInt64.toNat = first.toNat + steps := by
      have := b.toNat_lt
      exact toNat_toUInt64_of_lt (by omega)
    have lo := UInt64.le_iff_toNat_le.mp start
    have agree := hi (first.toNat + steps).toUInt64
      (UInt64.le_iff_toNat_le.mpr (by omega)) (UInt64.lt_iff_toNat_lt.mpr (by omega))
    unfold sweepMax at *
    simp only [List.range'_concat, Nat.one_mul, List.foldl_append, List.foldl_cons,
      List.foldl_nil, prev, agree]

/-- Every index of a window inside `[a, b]` maps to an epoch within `[first, b]` and `[a, b]`. -/
private theorem epoch_bounds_of_window {a b first : Epoch} (start : a ≤ first) {n : Nat}
    (finish : first.toNat + n ≤ b.toNat + 1) (i : Fin n) :
    a ≤ first + i.val.toUInt64 ∧ first ≤ first + i.val.toUInt64 ∧
      first + i.val.toUInt64 ≤ b := by
  have bound := b.toNat_lt
  have lo := UInt64.le_iff_toNat_le.mp start
  have pos := i.isLt
  have atIndex := toNat_toUInt64_of_lt (i := i.val) (by omega)
  have sum : first.toNat + i.val < 2 ^ 64 := by omega
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, atIndex, Nat.mod_eq_of_lt sum]
  omega

/-- Every entry of the stored least-distance vector is read from a two-epoch window. -/
theorem minDistances_recordAll_eq_leftMin
    -- Take any list of votes, first epoch, window width, and slot index.
    (votes : List AttestationData) (first : Epoch) {n : Nat} (i : Fin n) :
    -- The entry at `i` is the distance from its epoch to the two-epoch left read.
    (recordAll first votes : Spans n).minDistances[i] =
      (leftMin votes (max (first + i.val.toUInt64).toNat (first.toNat - 1)).toUInt64).map
        (· - (first + i.val.toUInt64)) := by
  rw [minDistances_recordAll, minSpan_kept_eq_leftMin]

/-- Every entry of the stored greatest-distance vector is rebuilt by sweeping two-epoch reads. -/
theorem maxDistances_recordAll_eq_sweepMax
    -- Take any list of votes, first epoch, window width, and slot index.
    (votes : List AttestationData) (first : Epoch) {n : Nat} (i : Fin n) :
    -- The entry at `i` is the distance from its epoch to the swept crossing maximum.
    (recordAll first votes : Spans n).maxDistances[i] =
      (sweepMax (rightMax votes) first ((first + i.val.toUInt64).toNat - first.toNat)).map
        (· - (first + i.val.toUInt64)) := by
  rw [maxDistances_recordAll]
  exact congrArg (Option.map (· - (first + i.val.toUInt64)))
    (crossingMax_eq_sweepMax votes first (first + i.val.toUInt64))

/-- Two-epoch reads on an interval agree exactly when every window inside it stays identical. -/
theorem recordAll_eq_interval_iff
    -- Take two vote histories and the endpoints of the epoch interval.
    (xs ys : List AttestationData) (a b : Epoch) :
    -- Left reads agree on `[a, b]` and right reads agree on `[a, b)`.
    ((∀ s, a ≤ s → s ≤ b → leftMin xs s = leftMin ys s) ∧
      (∀ s, a ≤ s → s < b → rightMax xs s = rightMax ys s)) ↔
    -- Exactly when every window within `[a, b]` agrees after any further votes.
    ∀ (added : List AttestationData) (first : Epoch) (n : Nat),
      a ≤ first → first.toNat + n ≤ b.toNat + 1 →
      (recordAll first (added ++ xs) : Spans n) = recordAll first (added ++ ys) := by
  constructor
  · rintro ⟨lo, hi⟩ added first n start finish
    apply recordAll_append_congr
    apply ext_of_getElem
    · rw [first_recordAll, first_recordAll]
    · intro i
      let epoch := first + i.val.toUInt64
      obtain ⟨l, f, r⟩ := epoch_bounds_of_window start finish i
      have le : first.toNat ≤ epoch.toNat := UInt64.le_iff_toNat_le.mp f
      have eq : max epoch.toNat (first.toNat - 1) = epoch.toNat := by omega
      rw [minDistances_recordAll_eq_leftMin, minDistances_recordAll_eq_leftMin]
      change (leftMin xs (max epoch.toNat (first.toNat - 1)).toUInt64).map (· - epoch) =
        (leftMin ys (max epoch.toNat (first.toNat - 1)).toUInt64).map (· - epoch)
      rw [eq, Nat.toUInt64_eq (n := epoch.toNat), UInt64.ofNat_toNat, lo epoch l r]
    · intro i
      let epoch := first + i.val.toUInt64
      obtain ⟨_, f, r⟩ := epoch_bounds_of_window start finish i
      have le : first.toNat ≤ epoch.toNat := UInt64.le_iff_toNat_le.mp f
      have endLe : epoch.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp r
      rw [maxDistances_recordAll_eq_sweepMax, maxDistances_recordAll_eq_sweepMax]
      change (sweepMax (rightMax xs) first (epoch.toNat - first.toNat)).map (· - epoch) =
        (sweepMax (rightMax ys) first (epoch.toNat - first.toNat)).map (· - epoch)
      rw [sweepMax_congr hi start _ (by omega)]
  · intro windows
    constructor
    · intro s start finish
      have same : (recordAll s xs : Spans 1) = recordAll s ys :=
        windows [] s 1 start (Nat.add_le_add_right (UInt64.le_iff_toNat_le.mp finish) 1)
      have test := congrArg (fun (w : Spans 1) => w.minTarget s) same
      change (recordAll s xs : Spans 1).minTarget s = (recordAll s ys : Spans 1).minTarget s
        at test
      rw [minTarget_recordAll (by simp), minTarget_recordAll (by simp)] at test
      unfold leftMin
      rwa [minTarget_recordAll (by simp), minTarget_recordAll (by simp)]
    · intro s start finish
      have lt := UInt64.lt_iff_toNat_lt.mp finish
      have same : (recordAll s xs : Spans 2) = recordAll s ys :=
        windows [] s 2 start (by omega)
      unfold rightMax
      rw [same]

/-- Two-epoch reads agree everywhere exactly when every window agrees after any further votes. -/
theorem recordAll_eq_iff
    -- Take two vote histories.
    (xs ys : List AttestationData) :
    -- Both two-epoch reads agree at every epoch.
    (∀ s, leftMin xs s = leftMin ys s ∧ rightMax xs s = rightMax ys s) ↔
    -- Exactly when every window at every width agrees after any further votes.
    ∀ (added : List AttestationData) (first : Epoch) (n : Nat),
      (recordAll first (added ++ xs) : Spans n) = recordAll first (added ++ ys) := by
  constructor
  · intro agree added first n
    have lo : leftMin xs = leftMin ys := funext fun s => (agree s).1
    have hi : rightMax xs = rightMax ys := funext fun s => (agree s).2
    apply recordAll_append_congr
    apply ext_of_getElem
    · rw [first_recordAll, first_recordAll]
    · intro i
      rw [minDistances_recordAll_eq_leftMin, minDistances_recordAll_eq_leftMin, lo]
    · intro i
      rw [maxDistances_recordAll_eq_sweepMax, maxDistances_recordAll_eq_sweepMax, hi]
  · intro agree s
    have pair : (recordAll s xs : Spans 2) = recordAll s ys := agree [] s 2
    exact ⟨congrArg (fun spans => spans.minTarget s) pair,
      congrArg (fun spans => spans.maxTarget (s + 1)) pair⟩

end Spans

end EthLib.Consensus.Slasher
