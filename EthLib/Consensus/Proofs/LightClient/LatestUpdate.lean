module

public import EthLib.Consensus.LightClient.FullNode

/-!
# Proofs: the latest update of a full node

The selection yields nothing only for no candidates.

Otherwise it yields the first candidate of highest attested slot, then highest signature slot.
-/

@[expose] public section

namespace EthLib.Consensus

variable {preset : Preset}

/-- A later update has a higher attested slot, or the same one and a higher signature slot. -/
private theorem isLaterUpdate_iff {new old : AnyLightClientUpdate preset} :
    isLaterUpdate new old = true ↔
      old.2.attestedHeader.beacon.slot.toNat < new.2.attestedHeader.beacon.slot.toNat ∨
        (old.2.attestedHeader.beacon.slot.toNat = new.2.attestedHeader.beacon.slot.toNat ∧
          old.2.signatureSlot.toNat < new.2.signatureSlot.toNat) := by
  simp only [isLaterUpdate, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]

/-- An update is first latest in a list: earlier ones are below it, later ones not above it. -/
private def FirstLatest (update : AnyLightClientUpdate preset)
    (seen : List (AnyLightClientUpdate preset)) : Prop :=
  ∃ before after, seen = before ++ [update] ++ after ∧
    (∀ other ∈ before, isLaterUpdate update other = true) ∧
    ∀ other ∈ after, isLaterUpdate other update = false

/-- No update of the list is later than its first latest update. -/
private theorem FirstLatest.not_later {update other : AnyLightClientUpdate preset}
    {seen : List (AnyLightClientUpdate preset)} (first : FirstLatest update seen)
    (mem : other ∈ seen) : isLaterUpdate other update = false := by
  obtain ⟨before, after, rfl, earlier, later⟩ := first
  simp only [List.mem_append, List.mem_singleton] at mem
  rcases mem with (mem | rfl) | mem
  · have above := earlier other mem
    rw [isLaterUpdate_iff] at above
    rw [← Bool.not_eq_true, isLaterUpdate_iff]
    omega
  · rw [← Bool.not_eq_true, isLaterUpdate_iff]
    omega
  · exact later other mem

/-- A list has at most one first latest update. -/
private theorem FirstLatest.unique {one two : AnyLightClientUpdate preset}
    {seen : List (AnyLightClientUpdate preset)} (firstOne : FirstLatest one seen)
    (firstTwo : FirstLatest two seen) : one = two := by
  have oneAbove := fun {other} => firstOne.not_later (other := other)
  have twoAbove := fun {other} => firstTwo.not_later (other := other)
  obtain ⟨oneBefore, oneAfter, oneList, oneLower, -⟩ := firstOne
  obtain ⟨twoBefore, twoAfter, twoList, twoLower, -⟩ := firstTwo
  have oneMem : one ∈ seen := by simp [oneList]
  have twoMem : two ∈ seen := by simp [twoList]
  have oneAt : seen[oneBefore.length]? = some one := by simp [oneList]
  have twoAt : seen[twoBefore.length]? = some two := by simp [twoList]
  -- The one read first would be below the other, yet not below it.
  rcases Nat.lt_trichotomy oneBefore.length twoBefore.length with lt | eq | gt
  · rw [twoList, List.append_assoc, List.getElem?_append_left lt] at oneAt
    have below := twoLower one (List.mem_of_getElem? oneAt)
    rw [oneAbove twoMem] at below
    exact absurd below Bool.false_ne_true
  · rw [eq, twoAt] at oneAt
    exact (Option.some.inj oneAt).symm
  · rw [oneList, List.append_assoc, List.getElem?_append_left gt] at twoAt
    have below := oneLower two (List.mem_of_getElem? twoAt)
    rw [twoAbove oneMem] at below
    exact absurd below Bool.false_ne_true

/-- The running best of the selection stays the first latest update of what it read. -/
private theorem firstLatest_foldl (more : List (AnyLightClientUpdate preset))
    {best : AnyLightClientUpdate preset} {seen : List (AnyLightClientUpdate preset)}
    (first : FirstLatest best seen) :
    FirstLatest (more.foldl (fun best u => if isLaterUpdate u best then u else best) best)
      (seen ++ more) := by
  induction more generalizing best seen with
  | nil => simpa using first
  | cons next rest ih =>
    rw [List.foldl_cons, ← List.singleton_append, ← List.append_assoc]
    apply ih
    split
    · rename_i later
      -- A later candidate is above every update read so far.
      refine ⟨seen, [], by simp, fun other mem => ?_, by simp⟩
      have notAbove := first.not_later mem
      rw [← Bool.not_eq_true, isLaterUpdate_iff] at notAbove
      rw [isLaterUpdate_iff] at later ⊢
      omega
    · rename_i notLater
      -- A candidate that is not later joins the updates after the running best.
      obtain ⟨before, after, rfl, earlier, others⟩ := first
      refine ⟨before, after ++ [next], by simp, earlier, fun other mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact others other mem
      · rw [List.mem_singleton.mp mem]
        exact Bool.eq_false_iff.mpr notLater

/-- A node with no candidate gives no latest update, and otherwise it gives one. -/
theorem latestUpdate_eq_none_iff (candidates : List (AnyLightClientUpdate preset)) :
    latestUpdate candidates = none ↔ candidates = [] := by
  cases candidates with
  | nil => simp [latestUpdate]
  | cons first rest => simp [latestUpdate]

/-- The latest update is the first candidate of highest attested slot, then signature slot. -/
theorem latestUpdate_eq_some_iff {candidates : List (AnyLightClientUpdate preset)}
    {update : AnyLightClientUpdate preset} :
    -- The latest update of the candidates is `update`.
    latestUpdate candidates = some update ↔
      -- The update is a candidate, after those in `before` and before those in `after`.
      ∃ before after, candidates = before ++ [update] ++ after ∧
        -- The update is later than each candidate before it.
        (∀ other ∈ before, isLaterUpdate update other = true) ∧
        -- No candidate after it is later than the update.
        ∀ other ∈ after, isLaterUpdate other update = false := by
  -- The selection gives the first latest update of a nonempty list.
  have chosen : ∀ {chosen}, latestUpdate candidates = some chosen →
      FirstLatest chosen candidates := by
    intro chosen found
    cases candidates with
    | nil => simp [latestUpdate] at found
    | cons first rest =>
      simp only [latestUpdate, Option.some.injEq] at found
      rw [← found, ← List.singleton_append]
      exact firstLatest_foldl rest ⟨[], [], by simp, by simp, by simp⟩
  constructor
  · exact chosen
  · intro first
    obtain ⟨before, after, list, -⟩ := id first
    cases found : latestUpdate candidates with
    | none =>
      rw [latestUpdate_eq_none_iff, list] at found
      simp at found
    | some chosen' => rw [(chosen found).unique first]

/-- The latest update is one of the candidates. -/
theorem latestUpdate_mem {candidates : List (AnyLightClientUpdate preset)}
    {update : AnyLightClientUpdate preset} (found : latestUpdate candidates = some update) :
    update ∈ candidates := by
  obtain ⟨before, after, rfl, -⟩ := latestUpdate_eq_some_iff.mp found
  simp

/-- No candidate is later than the latest update. -/
theorem latestUpdate_not_isLaterUpdate {candidates : List (AnyLightClientUpdate preset)}
    {update : AnyLightClientUpdate preset} (found : latestUpdate candidates = some update) :
    ∀ other ∈ candidates, isLaterUpdate other update = false :=
  fun _ mem => FirstLatest.not_later (latestUpdate_eq_some_iff.mp found) mem

/-- The latest update has an attested slot at least that of every candidate. -/
theorem latestUpdate_attestedSlot_max {candidates : List (AnyLightClientUpdate preset)}
    {update : AnyLightClientUpdate preset} (found : latestUpdate candidates = some update) :
    ∀ other ∈ candidates,
      other.2.attestedHeader.beacon.slot ≤ update.2.attestedHeader.beacon.slot := by
  intro other mem
  have notLater := latestUpdate_not_isLaterUpdate found other mem
  rw [← Bool.not_eq_true, isLaterUpdate_iff] at notLater
  rw [UInt64.le_iff_toNat_le]
  omega

end EthLib.Consensus
