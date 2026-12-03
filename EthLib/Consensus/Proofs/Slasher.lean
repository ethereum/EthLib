module

public import EthLib.Consensus.Slasher
public import EthLib.Consensus.Proofs.Transition.Block

/-!
# Proofs: what a slasher finds among the recorded votes of one validator

A slasher reports a new vote exactly when it is slashable with a recorded vote, in one order.

The one exception is a double vote with two different data of one root.

A window of recent epochs loses the votes before it that surround a new vote or double it.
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

end EthLib.Consensus.Slasher
