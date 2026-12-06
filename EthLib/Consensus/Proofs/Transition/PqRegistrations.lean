module

public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Base.Proofs.MapM
import Mathlib.Data.List.Nodup

/-!
# Proofs: the PQ registration requests

A PQ registration request writes only the registrations of its kind, or fails on an overflow.

So the PQ registration requests of a payload write only the two lists of registrations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A validator PQ registration request writes only the registrations of validators. -/
theorem processValidatorPqRegistrationRequest_eq {heze : .hegota ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    ∃ registrations, after = { state with validatorPqRegistrations := registrations } := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- A builder PQ registration request writes only the registrations of builders. -/
theorem processBuilderPqRegistrationRequest_eq {heze : .hegota ≤ fork}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    ∃ registrations, after = { state with builderPqRegistrations := registrations } := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- The PQ registration requests of a payload write only the two lists of registrations. -/
theorem processParentPqRegistrations_eq {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after) :
    ∃ validatorRegistrations builderRegistrations, after = { state with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations } := by
  -- The writes of the registrations form a frame that each request keeps.
  let Writes : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ v b, t = { s with validatorPqRegistrations := v, builderPqRegistrations := b }
  have refl : ∀ s, Writes s s := fun s =>
    ⟨s.validatorPqRegistrations, s.builderPqRegistrations, rfl⟩
  have trans : ∀ {s t u}, Writes s t → Writes t u → Writes s u := by
    rintro _ _ _ ⟨_, _, rfl⟩ ⟨v, b, rfl⟩
    exact ⟨v, b, rfl⟩
  unfold processParentPqRegistrations at computed
  split at computed
  · rename_i heze
    obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
    rw [← Array.foldlM_toList] at validators builders
    have first : Writes state middle := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨v, rfl⟩ := processValidatorPqRegistrationRequest_eq step
      exact ⟨v, s.builderPqRegistrations, rfl⟩) validators
    have second : Writes middle after := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨b, rfl⟩ := processBuilderPqRegistrationRequest_eq step
      exact ⟨s.validatorPqRegistrations, b, rfl⟩) builders
    exact trans first second
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact refl _

/-- A key outside a list of entries is the key of no entry, when no entry has that key. -/
private theorem key_not_mem {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β} {list : Array α}
    {item : α} (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    keys item ∉ list.toList.map keys := by
  intro mem
  obtain ⟨entry, member, same⟩ := List.mem_map.mp mem
  apply fresh
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨entry, member, by simp [same]⟩

/-- Writing an entry with a fresh key keeps the keys distinct. -/
private theorem nodup_map_set {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {index : Nat} {inside : index < list.size} {item : α}
    (distinct : (list.toList.map keys).Nodup)
    (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    ((list.set index item inside).toList.map keys).Nodup := by
  rw [Array.toList_set, List.map_set]
  exact distinct.set (key_not_mem fresh)

/-- Appending an entry with a fresh key keeps the keys distinct. -/
private theorem nodup_map_push {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {item : α} (distinct : (list.toList.map keys).Nodup)
    (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    ((list.push item).toList.map keys).Nodup := by
  rw [Array.toList_push, List.map_append, List.nodup_append]
  refine ⟨distinct, by simp, fun _ mem _ named => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at named
  exact fun equal => key_not_mem fresh (named ▸ equal ▸ mem)

/-- A validator PQ registration request keeps the first 32 bytes of the registered data distinct.

So no two validators hold the same PQ key. -/
theorem processValidatorPqRegistrationRequest_keys_nodup {heze : .hegota ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (pqKey ·.pqData)).Nodup) :
    ((after.validatorPqRegistrations heze).data.toList.map (pqKey ·.pqData)).Nodup := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set (keys := fun r : ValidatorPQRegistration => pqKey r.pqData) distinct ?_
       assumption)
    | (refine nodup_map_push (keys := fun r : ValidatorPQRegistration => pqKey r.pqData) distinct ?_
       assumption)

/-- A builder PQ registration request keeps the registered data of builders distinct. -/
theorem processBuilderPqRegistrationRequest_data_nodup {heze : .hegota ≤ fork}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup) :
    ((after.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set (keys := fun r : BuilderPQRegistration => r.pqData) distinct ?_
       assumption)
    | (refine nodup_map_push (keys := fun r : BuilderPQRegistration => r.pqData) distinct ?_
       assumption)

end EthLib.Consensus
