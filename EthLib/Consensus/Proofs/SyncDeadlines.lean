module

public import EthLib.Consensus.Time

/-!
# Proofs: the deadlines of the sync committee, and whole seconds

From Altair a sync committee message and a contribution are each due at a part of the slot.

From Gloas both parts are earlier, as EIP-7732 specifies.

A time in milliseconds gives its whole seconds, rounded down.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {config : Config} {fork : Fork}

/-- From Gloas, a sync committee message is due at the part that Gloas gives. -/
theorem getSyncMessageDueMs_of_gloas (gloas : .glamsterdam ≤ fork) :
    getSyncMessageDueMs config fork =
      getSlotComponentDurationMs config config.SYNC_MESSAGE_DUE_BPS_GLOAS := by
  simp only [getSyncMessageDueMs, ge_iff_le, gloas, ↓reduceIte]

/-- Before Gloas, a sync committee message is due at the part given before Gloas. -/
theorem getSyncMessageDueMs_of_lt (before : fork < .glamsterdam) :
    getSyncMessageDueMs config fork =
      getSlotComponentDurationMs config config.SYNC_MESSAGE_DUE_BPS := by
  have later : ¬ fork ≥ .glamsterdam := Nat.not_le_of_lt before
  simp only [getSyncMessageDueMs, later, ↓reduceIte]

/-- From Gloas, a sync committee contribution is due at the part that Gloas gives. -/
theorem getContributionDueMs_of_gloas (gloas : .glamsterdam ≤ fork) :
    getContributionDueMs config fork =
      getSlotComponentDurationMs config config.CONTRIBUTION_DUE_BPS_GLOAS := by
  simp only [getContributionDueMs, ge_iff_le, gloas, ↓reduceIte]

/-- Before Gloas, a sync committee contribution is due at the part given before Gloas. -/
theorem getContributionDueMs_of_lt (before : fork < .glamsterdam) :
    getContributionDueMs config fork =
      getSlotComponentDurationMs config config.CONTRIBUTION_DUE_BPS := by
  have later : ¬ fork ≥ .glamsterdam := Nat.not_le_of_lt before
  simp only [getContributionDueMs, later, ↓reduceIte]

/-- A time of `t` milliseconds is `floor(t / 1000)` whole seconds. -/
theorem millisecondsToSeconds_toNat (milliseconds : UInt64) :
    (millisecondsToSeconds milliseconds).toNat = milliseconds.toNat / 1000 := by
  simp [millisecondsToSeconds, UInt64.toNat_div]

end EthLib.Consensus
