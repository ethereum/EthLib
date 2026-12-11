module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.Transition.FfgStake

/-!
# Proofs: the votes for the current target

A sum of balances succeeds when each weight succeeds and the total fits in 64 bits.

The estimate of the votes for the target of the current epoch reads the pulled-up head state.

It sums the effective balances of the active validators that are not slashed there.

Only those whose latest vote is for the target count, and no equivocator counts.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- The fold of a sum succeeds exactly when each weight does, and adds them to its start. -/
private theorem foldlM_sumGwei_ok_iff {α : Type} {weight : α → Except ForkChoiceError Gwei} :
    ∀ {items : List α} {start sum : Nat},
      items.foldlM (fun sum item => return sum + (← weight item).toNat) start = .ok sum ↔
        ∃ weights : List Gwei, items.mapM weight = .ok weights ∧
          sum = start + (weights.map UInt64.toNat).sum
  | [], start, sum => by
    simp [pure, Except.pure, eq_comm]
  | first :: rest, start, sum => by
    simp only [List.foldlM_cons, bind_ok_iff, pure, Except.pure, Except.ok.injEq, mapM_cons_ok]
    constructor
    · rintro ⟨_, ⟨value, valueOk, rfl⟩, folded⟩
      obtain ⟨weights, weightsOk, rfl⟩ := foldlM_sumGwei_ok_iff.mp folded
      exact ⟨value :: weights, ⟨value, weights, valueOk, weightsOk, rfl⟩, by simp; omega⟩
    · rintro ⟨_, ⟨value, weights, valueOk, weightsOk, rfl⟩, rfl⟩
      exact ⟨_, ⟨value, valueOk, rfl⟩,
        foldlM_sumGwei_ok_iff.mpr ⟨weights, weightsOk, by simp; omega⟩⟩

/-- A sum of weights is computed exactly when each weight is computed, in order.

The sum of the weights must also fit in 64 bits, and it is then the total. -/
theorem sumGwei_eq_ok_iff {α : Type} {items : List α} {weight : α → Except ForkChoiceError Gwei}
    {total : Gwei} :
    sumGwei items weight = .ok total ↔ ∃ weights : List Gwei, items.mapM weight = .ok weights ∧
      (weights.map UInt64.toNat).sum < 2 ^ 64 ∧ total.toNat = (weights.map UInt64.toNat).sum := by
  simp only [sumGwei, bind_ok_iff, foldlM_sumGwei_ok_iff, Nat.zero_add]
  constructor
  · rintro ⟨_, ⟨weights, weightsOk, rfl⟩, summed⟩
    split at summed
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at summed
    · rename_i small
      simp only [pure, Except.pure, Except.ok.injEq] at summed
      subst summed
      refine ⟨weights, weightsOk, by omega, ?_⟩
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · rintro ⟨weights, weightsOk, small, summed⟩
    refine ⟨_, ⟨weights, weightsOk, rfl⟩, ?_⟩
    simp only [Nat.not_le.mpr small, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
    rw [← summed, Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- A sum is computed when each weight is, and each computed weight is a given value. -/
private theorem sumGwei_eq_ok_of_each {α : Type} {items : List α}
    {weight : α → Except ForkChoiceError Gwei} {value : α → Nat} {total : Gwei}
    (each : ∀ item ∈ items, ∃ computed, weight item = .ok computed)
    (part : ∀ item computed, weight item = .ok computed → computed.toNat = value item)
    (summed : total.toNat = (items.map value).sum) : sumGwei items weight = .ok total := by
  obtain ⟨weights, weightsOk⟩ := mapM_exists_ok each
  have same := map_of_mapM_ok part weightsOk
  exact sumGwei_eq_ok_iff.mpr
    ⟨weights, weightsOk, same ▸ summed ▸ total.toNat_lt, same ▸ summed⟩

namespace Store

variable {config : Config} {store : Store preset}

/-- The estimate of the votes for the current target, in full.

The target and the pulled-up state of the head must be computed.

So must the active validators of that state that are not slashed.

For each of them with a latest vote and not an equivocator, the checkpoint of its vote is computed.

The estimate is the sum of the balances of those whose checkpoint is the target.

That sum must fit in 64 bits. -/
theorem getCurrentTargetScore_eq_ok_iff {head : Root} {score : Gwei} :
    store.getCurrentTargetScore config fork head = .ok score ↔
      ∃ (target : Checkpoint) (stateFork : Fork) (state : BeaconState preset stateFork)
        (counted : List ValidatorIndex),
        store.getCurrentTarget config fork head = .ok target ∧
        store.getPulledUpHeadState config head = .ok ⟨stateFork, state⟩ ∧
        (getActiveValidatorIndices state (getCurrentEpoch state)).filterM
          (fun index => return !(← validatorAt state index).slashed) =
            (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) ∧
        (∀ index ∈ counted, ∀ message, store.latestMessages[index]? = some message →
          index ∉ store.equivocatingIndices →
            ∃ checkpoint, store.getCheckpointForBlock fork message.root (message.epoch preset) =
              .ok checkpoint) ∧
        score.toNat = (counted.map fun index =>
          match store.latestMessages[index]? with
          | none => 0
          | some message =>
            if index ∈ store.equivocatingIndices then 0
            else if (store.getCheckpointForBlock fork message.root
              (message.epoch preset)).toOption = some target
            then balanceAt state index.toNat else 0).sum := by
  -- Each computed weight is the balance of a vote for the target, and zero otherwise.
  have part : ∀ {target : Checkpoint} {stateFork : Fork} {state : BeaconState preset stateFork}
      (index : ValidatorIndex) (computed : Gwei),
      (do
        match store.latestMessages[index]? with
        | none => return 0
        | some message =>
          if index ∈ store.equivocatingIndices then return 0
          have epoch := message.epoch preset
          if target = (← store.getCheckpointForBlock fork message.root epoch) then
            return (← validatorAt state index).effectiveBalance
          else return 0 : Except ForkChoiceError Gwei) = .ok computed →
      computed.toNat = match store.latestMessages[index]? with
        | none => 0
        | some message =>
          if index ∈ store.equivocatingIndices then 0
          else if (store.getCheckpointForBlock fork message.root
            (message.epoch preset)).toOption = some target
          then balanceAt state index.toNat else 0 := by
    intro target stateFork state index computed computedOk
    cases latest : store.latestMessages[index]? with
    | none =>
      have zero : computed = 0 := by simpa [latest, pure, Except.pure] using computedOk.symm
      simp [zero]
    | some message =>
      by_cases equivocating : index ∈ store.equivocatingIndices
      · have zero : computed = 0 := by
          simpa [latest, equivocating, pure, Except.pure] using computedOk.symm
        simp [equivocating, zero]
      · simp only [latest, equivocating, ↓reduceIte, bind_ok_iff] at computedOk
        obtain ⟨checkpoint, checkpointOk, computedOk⟩ := computedOk
        by_cases same : target = checkpoint
        · subst checkpoint
          simp only [↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computedOk
          obtain ⟨validator, found, rfl⟩ := computedOk
          simp [equivocating, checkpointOk, Except.toOption, balanceAt,
            validatorAt_ok_iff.mp found]
        · have zero : computed = 0 := by simpa [same, pure, Except.pure] using computedOk.symm
          simp [equivocating, checkpointOk, Ne.symm same, zero, Except.toOption]
  constructor
  · intro scoreOk
    simp only [getCurrentTargetScore, bind_ok_iff] at scoreOk
    obtain ⟨target, targetOk, ⟨stateFork, state⟩, stateOk, counted, countedOk, summed⟩ := scoreOk
    refine ⟨target, stateFork, state, counted, targetOk, stateOk, countedOk, ?_,
      toNat_eq_of_sumGwei summed fun index _ computed computedOk => part _ _ computedOk⟩
    intro index member message latest honest
    obtain ⟨weights, weightsOk, -⟩ := sumGwei_eq_ok_iff.mp summed
    obtain ⟨computed, computedOk⟩ := mapM_ok_of_mem weightsOk index member
    simp only [latest, honest, ↓reduceIte, bind_ok_iff] at computedOk
    obtain ⟨checkpoint, checkpointOk, -⟩ := computedOk
    exact ⟨checkpoint, checkpointOk⟩
  · rintro ⟨target, stateFork, state, counted, targetOk, stateOk, countedOk, found, equality⟩
    unfold getCurrentTargetScore
    refine bind_ok_iff.mpr ⟨target, targetOk, bind_ok_iff.mpr ⟨⟨stateFork, state⟩, stateOk,
      bind_ok_iff.mpr ⟨counted, countedOk, sumGwei_eq_ok_of_each ?_ part equality⟩⟩⟩
    intro index member
    cases latest : store.latestMessages[index]? with
    | none => exact ⟨0, by simp [pure, Except.pure]⟩
    | some message =>
      by_cases equivocating : index ∈ store.equivocatingIndices
      · exact ⟨0, by simp [equivocating, pure, Except.pure]⟩
      · obtain ⟨checkpoint, checkpointOk⟩ := found index member message latest equivocating
        by_cases same : target = checkpoint
        · subst checkpoint
          have passes := passes_of_mem_filterM_ok countedOk member
          simp only [bind_ok_iff] at passes
          obtain ⟨validator, validatorOk, -⟩ := passes
          exact ⟨validator.effectiveBalance, by
            simp [equivocating, checkpointOk, validatorOk, bind, Except.bind, pure,
              Except.pure]⟩
        · exact ⟨0, by
            simp [equivocating, checkpointOk, same, bind, Except.bind, pure, Except.pure]⟩

end Store

end EthLib.Consensus
