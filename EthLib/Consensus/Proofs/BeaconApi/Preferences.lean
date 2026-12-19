module

public import EthLib.Base.Proofs.Fork
public import EthLib.Consensus.BeaconApi.Preferences
public import EthLib.Consensus.Proofs.BeaconApi.Outcome

/-!
# Proofs: the endpoints of the preferences of proposers

The answer to builder preferences lists each entry that failed, with its position and its reason.

It accepts the submission exactly when every entry passed.

The proposer preferences answer holds exactly those that match the filters.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

/-- A position and a message are a failure exactly when the entry there fails with it.

The reason is an empty URL, empty auth data, or the error of its builder. -/
theorem mem_builderPreferencesFailures {answer : BuilderAnswer}
    {entries : List BuilderPreferencesEntry} {index : Nat} {message : String} :
    (index, message) ∈ builderPreferencesFailures answer entries ↔
      ∃ entry, entries[index]? = some entry ∧ entry.failure answer = some message := by
  simp only [builderPreferencesFailures, List.mem_filterMap, Option.map_eq_some_iff,
    Prod.mk.injEq, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨entry, position, found, reason, failed, rfl, rfl⟩
    exact ⟨entry, found, failed⟩
  · rintro ⟨entry, found, failed⟩
    exact ⟨entry, index, found, message, failed, rfl, rfl⟩

/-- No entry fails exactly when each entry of the request passes. -/
theorem builderPreferencesFailures_eq_nil_iff {answer : BuilderAnswer}
    {entries : List BuilderPreferencesEntry} :
    builderPreferencesFailures answer entries = [] ↔
      ∀ entry ∈ entries, entry.failure answer = none := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro none entry mem
    obtain ⟨position, found⟩ := List.mem_iff_getElem?.mp mem
    cases failed : entry.failure answer with
    | none => rfl
    | some message =>
      exact absurd (mem_builderPreferencesFailures.mpr ⟨entry, found, failed⟩) (none _)
  · rintro all ⟨index, message⟩ mem
    obtain ⟨entry, found, failed⟩ := mem_builderPreferencesFailures.mp mem
    rw [all entry (List.mem_of_getElem? found)] at failed
    cases failed

/-- An answer of the node lists exactly the entries that fail, with their positions. -/
theorem failures_of_submitBuilderPreferences {preset : Preset} {fork : Fork}
    {answer : BuilderAnswer} {entries : List BuilderPreferencesEntry} {outcome : SubmitOutcome}
    (answered : submitBuilderPreferences preset fork answer entries = .ok outcome) :
    outcome.failures = builderPreferencesFailures answer entries := by
  unfold submitBuilderPreferences at answered
  split at answered
  · split at answered
    · cases answered
    · cases answered
      simp
  · cases answered

/-- The node accepts a submission exactly when, from Gloas and within the bound, no entry fails. -/
theorem submitBuilderPreferences_accepted_iff {preset : Preset} {fork : Fork}
    {answer : BuilderAnswer} {entries : List BuilderPreferencesEntry} :
    submitBuilderPreferences preset fork answer entries = .ok .accepted ↔
      .glamsterdam ≤ fork ∧ entries.length ≤ maxBuilderPreferencesEntries preset ∧
        ∀ entry ∈ entries, entry.failure answer = none := by
  rw [← builderPreferencesFailures_eq_nil_iff]
  unfold submitBuilderPreferences
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases over : maxBuilderPreferencesEntries preset < entries.length
    · simp only [gloas, over, ↓reduceIte, reduceCtorEq, false_iff]
      omega
    · have within : entries.length ≤ maxBuilderPreferencesEntries preset := by omega
      simp [gloas, over, within]
  · simp [gloas]

/-- From Gloas, within the bound, the node answers with the failures of the entries, by index. -/
theorem submitBuilderPreferences_of_gloas {preset : Preset} {fork : Fork}
    (gloas : .glamsterdam ≤ fork) (answer : BuilderAnswer) {entries : List BuilderPreferencesEntry}
    (within : entries.length ≤ maxBuilderPreferencesEntries preset) :
    submitBuilderPreferences preset fork answer entries =
      .ok (.ofFailures (builderPreferencesFailures answer entries)) := by
  simp [submitBuilderPreferences, gloas, Nat.not_lt.mpr within]

/-- From Gloas, the node refuses a list over its bound with code 400, and no index. -/
theorem submitBuilderPreferences_of_bound_lt {preset : Preset} {fork : Fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) (answer : BuilderAnswer) {entries : List BuilderPreferencesEntry}
    -- The list has more entries than the bound.
    (over : maxBuilderPreferencesEntries preset < entries.length) :
    -- The node answers with code 400 and the message below, without stack traces.
    submitBuilderPreferences preset fork answer entries =
      .error
        { code := 400
          message := "too many builder preferences entries"
          stacktraces := none } := by
  simp [submitBuilderPreferences, gloas, over]

/-- Before Gloas, the node refuses a submission of builder preferences with code 400. -/
theorem submitBuilderPreferences_of_lt {preset : Preset} {fork : Fork}
    (early : fork < .glamsterdam) (answer : BuilderAnswer)
    (entries : List BuilderPreferencesEntry) :
    submitBuilderPreferences preset fork answer entries =
      .error
        { code := 400, message := "builder preferences start at Gloas", stacktraces := none } := by
  have : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  simp [submitBuilderPreferences, this]

/-- An entry with an empty URL fails, whatever its builder would answer. -/
theorem BuilderPreferencesEntry.failure_of_url_empty {entry : BuilderPreferencesEntry}
    (empty : entry.url.text.isEmpty = true) (answer : BuilderAnswer) :
    entry.failure answer = some "the url of the entry is empty" := by
  simp [BuilderPreferencesEntry.failure, empty]

/-- An entry with a URL and empty auth data fails, whatever its builder would answer. -/
theorem BuilderPreferencesEntry.failure_of_auth_empty {entry : BuilderPreferencesEntry}
    (url : entry.url.text.isEmpty = false) (empty : entry.auth.message.data.data.isEmpty = true)
    (answer : BuilderAnswer) :
    entry.failure answer = some "the auth data of the entry is empty" := by
  simp [BuilderPreferencesEntry.failure, url, empty]

/-- An entry with a URL and auth data fails exactly as its builder answers its request. -/
theorem BuilderPreferencesEntry.failure_eq_answer {entry : BuilderPreferencesEntry}
    (url : entry.url.text.isEmpty = false) (data : entry.auth.message.data.data.isEmpty = false)
    (answer : BuilderAnswer) :
    entry.failure answer = answer entry.url.text entry.proposerPubkey entry.request := by
  simp [BuilderPreferencesEntry.failure, url, data]

/-- The proposer preferences answer is a part of the known ones, in the order of the node. -/
theorem selectProposerPreferences_sublist {fork : Fork}
    (known : List (SignedProposerPreferences fork)) (slot : Option Slot)
    (dependentRoot : Option Root) :
    (selectProposerPreferences known slot dependentRoot).Sublist known :=
  List.filter_sublist

/-- With no filter, the proposer preferences answer holds every known one. -/
theorem selectProposerPreferences_none {fork : Fork}
    (known : List (SignedProposerPreferences fork)) :
    selectProposerPreferences known none none = known := by
  simp [selectProposerPreferences]

/-- The proposer preferences answer holds exactly the known ones that match each filter. -/
theorem mem_selectProposerPreferences {fork : Fork}
    {known : List (SignedProposerPreferences fork)} {slot : Option Slot}
    {dependentRoot : Option Root} {signed : SignedProposerPreferences fork} :
    signed ∈ selectProposerPreferences known slot dependentRoot ↔
      signed ∈ known ∧ (∀ wanted ∈ slot, wanted = signed.message.proposalSlot) ∧
        ∀ wanted ∈ dependentRoot, wanted = signed.message.dependentRoot := by
  cases slot <;> cases dependentRoot <;> simp [selectProposerPreferences]

/-- From Gloas, the proposer preferences answer has the fork version and the matching ones. -/
theorem proposerPreferencesResponse_of_gloas {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (known : List (SignedProposerPreferences fork)) (slot : Option Slot)
    (dependentRoot : Option Root) :
    proposerPreferencesResponse fork known slot dependentRoot =
      (poolJson (selectProposerPreferences known slot dependentRoot)).map
        fun data => { version := fork.consensusVersion?, data } := by
  unfold proposerPreferencesResponse
  rw [ite_eq_left_iff.mpr (fun no => absurd gloas no)]
  cases poolJson (selectProposerPreferences known slot dependentRoot) <;> rfl

/-- Before Gloas, the proposer preferences answer is an error with code 400. -/
theorem proposerPreferencesResponse_of_lt {fork : Fork} (early : fork < .glamsterdam)
    (known : List (SignedProposerPreferences fork)) (slot : Option Slot)
    (dependentRoot : Option Root) :
    proposerPreferencesResponse fork known slot dependentRoot =
      .error
        { code := 400, message := "proposer preferences start at Gloas", stacktraces := none } := by
  have : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  simp [proposerPreferencesResponse, this]

end EthLib.Consensus.BeaconApi
