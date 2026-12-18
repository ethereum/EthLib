module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Base.Proofs.Toolchain.ListControl

/-!
# Proofs: the votes for the current target

The estimate of the votes for the target of the current epoch reads the pulled-up head state.

It sums the effective balances of the active validators that are not slashed there.

Only those whose latest vote is for the target count, and no equivocator counts.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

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

/-- Over indices of the registry, the slashing test of the rule keeps the unslashed validators. -/
private theorem filterM_unslashed_eq {stateFork : Fork} {state : BeaconState preset stateFork}
    {indices : List ValidatorIndex}
    (inside : ∀ index ∈ indices, index.toNat < state.validators.data.size) :
    indices.filterM (fun index => return !(← validatorAt state index).slashed) =
      (Except.ok (indices.filter fun index =>
        state.validators.data[index.toNat]?.any fun validator => !validator.slashed) :
        Except ForkChoiceError (List ValidatorIndex)) := by
  have aux : ∀ (rest kept : List ValidatorIndex),
      (∀ index ∈ rest, index.toNat < state.validators.data.size) →
      List.filterAuxM (fun index =>
          (return !(← validatorAt state index).slashed : Except ForkChoiceError Bool)) rest kept =
        .ok ((rest.filter fun index =>
          state.validators.data[index.toNat]?.any fun validator => !validator.slashed).reverse ++
            kept) := by
    intro rest
    induction rest with
    | nil => intro kept _; simp [Toolchain.List.filterAuxM_nil, pure, Except.pure]
    | cons first rest ih =>
      intro kept inside
      have bound := inside first List.mem_cons_self
      have found : validatorAt state first = .ok state.validators.data[first.toNat] :=
        validatorAt_ok_iff.mpr (Array.getElem?_eq_getElem bound)
      have later := fun kept =>
        ih kept fun index member => inside index (List.mem_cons_of_mem _ member)
      rw [Toolchain.List.filterAuxM_cons]
      simp only [later]
      simp only [found, bind, Except.bind, pure, Except.pure]
      cases slashed : state.validators.data[first.toNat].slashed <;>
        simp [Array.getElem?_eq_getElem bound, slashed]
  rw [Toolchain.List.filterM_eq, aux _ _ inside]
  simp [bind, Except.bind, pure, Except.pure]

/-- The estimate of the votes for the current target, in full. -/
theorem getCurrentTargetScore_eq_ok_iff {head : Root} {score : Gwei} :
    -- The estimate of the votes for the current target of `head` is `score`.
    store.getCurrentTargetScore config fork head = .ok score ↔
      -- Exactly then, a target, a state and a list `counted` of validator indices exist.
      ∃ (target : Checkpoint) (stateFork : Fork) (state : BeaconState preset stateFork)
        (counted : List ValidatorIndex),
        -- The current target in the chain of `head` is computed as `target`.
        store.getCurrentTarget config fork head = .ok target ∧
        -- The pulled-up state of `head` is computed as `state`.
        store.getPulledUpHeadState config head = .ok ⟨stateFork, state⟩ ∧
        -- The active validators of its current epoch that are not slashed there are `counted`.
        counted = (getActiveValidatorIndices state (getCurrentEpoch state)).filter
          (fun index => state.validators.data[index.toNat]?.any fun validator =>
            !validator.slashed) ∧
        -- Each counted non-equivocator with a latest vote has the checkpoint of its vote computed.
        (∀ index ∈ counted, ∀ message, store.latestMessages[index]? = some message →
          index ∉ store.equivocatingIndices →
            ∃ checkpoint, store.getCheckpointForBlock fork message.root (message.epoch preset) =
              .ok checkpoint) ∧
        -- The 64-bit `score` sums the balances of the counted non-equivocators voting for `target`.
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
    rw [filterM_unslashed_eq fun _ member => lt_size_of_mem_getActiveValidatorIndices member,
      Except.ok.injEq] at countedOk
    refine ⟨target, stateFork, state, counted, targetOk, stateOk, countedOk.symm, ?_,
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
      bind_ok_iff.mpr ⟨counted, countedOk ▸ filterM_unslashed_eq fun _ member =>
        lt_size_of_mem_getActiveValidatorIndices member,
        sumGwei_eq_ok_of_each ?_ part equality⟩⟩⟩
    intro index member
    cases latest : store.latestMessages[index]? with
    | none => exact ⟨0, by simp [pure, Except.pure]⟩
    | some message =>
      by_cases equivocating : index ∈ store.equivocatingIndices
      · exact ⟨0, by simp [equivocating, pure, Except.pure]⟩
      · obtain ⟨checkpoint, checkpointOk⟩ := found index member message latest equivocating
        by_cases same : target = checkpoint
        · subst checkpoint
          rw [countedOk, List.mem_filter, Option.any_eq_true] at member
          obtain ⟨-, validator, present, -⟩ := member
          have validatorOk := validatorAt_ok_iff.mpr present
          exact ⟨validator.effectiveBalance, by
            simp [equivocating, checkpointOk, validatorOk, bind, Except.bind, pure,
              Except.pure]⟩
        · exact ⟨0, by
            simp [equivocating, checkpointOk, same, bind, Except.bind, pure, Except.pure]⟩

end Store

end EthLib.Consensus
