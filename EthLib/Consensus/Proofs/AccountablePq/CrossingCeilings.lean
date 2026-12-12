module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryRecord

/-!
# Accountable safety across the upgrade to PQ, with every number read at the split state

The a priori drift at the state where a tail enters PQ is bounded from numbers read at `x`.

Those numbers form a record, and the bound is an envelope of that record.

The record reads at `x` all but the stake that the tails slash, for which it takes a number `s0`.

The bound is the envelope of the record at the horizon from the PQ fork epoch.

So either the bound holds, or SHA-256 collides, or a tail slashes indices of stake above `s0`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open Classical in
/-- The branch enters PQ by epoch `high + 1`, and its part up to that slot slashes above `s0`.

That part slashes above `s0` at `x`, or at the state where it enters PQ.

At `x` the stake is that of its unslashed active indices.

At the PQ entry state it is the effective stake of the indices not slashed at `x`.

Those indices may be outside the active indices of `x`. -/
def _root_.EthLib.Consensus.Run.SlashesAbove {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high s0 : Nat) : Prop :=
  ∃ (s t : ForkedBeaconState preset) (first : Run config checks x s)
    (ok : advanceSlotAcross config checks s = .ok t) (post : Run config checks t y),
    tail = (first.snoc (.slot ok)).append post ∧ s.fork < .pq ∧ .pq ≤ t.fork ∧
      (getCurrentEpoch t.state).toNat ≤ high + 1 ∧
      (s0 < Models.stake (indexWeight x.state)
          ((unslashedIndices x.state).filter ((first.snoc (.slot ok)).SlashingEvidenceAt ·)) ∨
        s0 < namedStake t.state fun i =>
          (first.snoc (.slot ok)).SlashingEvidenceAt i ∧ ¬ SlashedIndex x.state i)

open Classical in
/-- Unless the tail slashes above `s0`, the drift where it enters PQ is within the bound.

The bound is read at `x`, under the guard of the record. -/
theorem _root_.EthLib.Consensus.Run.pqEntryDriftWithin_of_record
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis config checks g) (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (electra : .pectra ≤ x.fork)
    (settled : config.ALTAIR_FORK_EPOCH.toNat < (getCurrentEpoch x.state).toNat)
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (keys : ¬ LegacyKeyCollision (shared.append tail).legacyKeys)
    (backlog : (shared.append tail).ConsolidationBacklogsBounded) {high s0 : Nat}
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    (guard : forkGuardAt config x high) (floor : CohortFloorPositive config x high)
    (guards : PqEntryGuards config x high s0) (kept : tail.RegistrationsKept high)
    (few : ¬ tail.SlashesAbove high s0) :
    tail.PqEntryDriftWithin high (pqEntryBound config x high s0) := by
  intro s t ok member early entered window
  -- The tail is a branch to `s`, the slot to `t`, and a rest from `t`.
  obtain ⟨first, post, split⟩ := tail.contains_split (.slot ok) member
  subst split
  have whole : shared.append ((first.snoc (.slot ok)).append post) =
      ((shared.append first).snoc (.slot ok)).append post :=
    Run.append_assoc shared _ post
  have keysT : ¬ LegacyKeyCollision ((shared.append first).snoc (.slot ok)).legacyKeys := by
    rw [whole] at keys
    exact Run.not_legacyKeyCollision_prefix _ _ keys
  have backlogT : (shared.append first).ConsolidationBacklogsBounded := by
    rw [whole] at backlog
    exact backlog.prefix.1
  -- The registry only grows, so the room at the end of the tail holds at `t`.
  have roomT : t.state.validators.data.size ≤ 2 ^ 40 :=
    (registryGrows_of_chainSteps post.chainSteps).trans
      (room (Nat.le_trans (Nat.le_trans (by decide) entered)
        (fork_le_of_chainSteps post.chainSteps)))
  -- The branch up to that slot slashes at most `s0`, at `x` and at `t`.
  have fewAtX : Models.stake (indexWeight x.state)
      ((unslashedIndices x.state).filter ((first.snoc (.slot ok)).SlashingEvidenceAt ·)) ≤ s0 :=
    Nat.le_of_not_lt fun above =>
      few ⟨s, t, first, ok, post, rfl, early, entered, window, .inl above⟩
  have fewAtT : namedStake t.state (fun i =>
      (first.snoc (.slot ok)).SlashingEvidenceAt i ∧ ¬ SlashedIndex x.state i) ≤ s0 :=
    Nat.le_of_not_lt fun above =>
      few ⟨s, t, first, ok, post, rfl, early, entered, window, .inr above⟩
  exact forkDrift_le_pqEntryBound shared first genesis parameters caps aligned twoSlots positive
    bands activation delay electra settled ok early entered roomT window below keysT backlogT guard
    floor
    guards (kept ok member early entered window) fewAtX fewAtT

open Classical in
/-- Accountable safety across a split at `x` before PQ, by index, with every number read at `x`.

The window of the conflict may cross PQ.

Each tail keeps the PQ registrations of the indices of `x` still unslashed and active at its entry.

That reads only a slot that enters PQ by epoch `j.epoch + 1`.

The bound reads a record of numbers at `x`, and a number `s0` for the stake that the tails slash.

Its guard is asked at the horizon from the PQ fork epoch.

The floor of the exiting keys is positive.

Then the unslashed active stake at `x` is at most three times the stake of its accountable indices.

The bound adds twice a sum of three terms.

They are three times the a priori drift at `x`, twice the unregistered stake at `x`, and the bound.

It says nothing unless less than a quarter of the unslashed active stake at `x` is unregistered.

On mainnet numbers it says something for short windows.

Take 34 million ETH in 1.06 million keys, no unregistered stake, and `s0 = 0`.

The activation and exit queues are empty, and 1000 consolidations are pending.

Take 1000 ETH of slack, 10000 ETH of capped excess, and 1000 exited keys still slashable.

Then the added term is about 0.12 of the stake for a window of 2 epochs from `x`, and 0.13 for 4.

It is about 0.18 for 10 epochs and 0.38 for 32, and it exceeds the stake past about 85.

At 4 epochs, each 0.1% of the stake in `s0` adds about 0.08, and each 1% unregistered 0.14.

Before Heze no index is registered, so the bound then says nothing.

When the guard of the window fails at `x`, it says nothing either.

Otherwise SHA-256 collides in a root of the runs, or a root is zero.

Otherwise a tail enters PQ in the window, and up to that slot slashes indices above `s0`.

That stake is read at `x`, or at its PQ entry state for the indices not slashed at `x`.

Those indices are attributable, since a block of the tail holds the evidence.

Accountable and attributable here mean attributable, not slashable in protocol.

The votes name one validator only if the checks of signatures and of key registrations are sound.

Those checks are BLS before PQ, STARK from PQ, and the source address of each registration.

This premise is on the checks that the runs applied, not a hypothesis of the statement. -/
theorem accountable_safety_across_pq_crossing {g x a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The preset orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The withdrawal delay is positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Assume that from Gloas the registry at the end of each run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- Assume that no two keys of either run derive one legacy key at the upgrade to PQ.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keysA : ¬ LegacyKeyCollision (shared.append left).legacyKeys)
    (keysB : ¬ LegacyKeyCollision (shared.append right).legacyKeys)
    -- Assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : config.WithdrawalDelaysOrdered)
    -- Assume that each consolidation backlog of either run before PQ fits that delay.
    (backlogA : (shared.append left).ConsolidationBacklogsBounded)
    (backlogB : (shared.append right).ConsolidationBacklogsBounded)
    (j : Checkpoint)
    -- The split state is from Electra and before PQ, after the Altair fork epoch.
    --
    -- So the window through epoch `j.epoch + 1` may cross PQ, and it ends before the far future.
    (electra : .pectra ≤ x.fork) (before : x.fork < .pq)
    (settled : config.ALTAIR_FORK_EPOCH.toNat < (getCurrentEpoch x.state).toNat)
    (below : j.epoch.toNat + 3 < FAR_FUTURE_EPOCH.toNat)
    -- Assume that each tail keeps the PQ registrations of `x` still counted when it enters PQ.
    --
    -- This reads only a slot that enters PQ by epoch `j.epoch + 1`.
    (keptA : left.RegistrationsKept j.epoch.toNat)
    (keptB : right.RegistrationsKept j.epoch.toNat)
    -- The floor of the exiting keys is positive, and the guard of the record holds, both at `x`.
    (floor : CohortFloorPositive config x j.epoch.toNat) {s0 : Nat}
    (guards : PqEntryGuards config x j.epoch.toNat s0)
    -- Each run weighs its active indices above 1.5 increments at epoch calls after epoch 1.
    --
    -- This holds through epoch `j.epoch + 1`.
    (enoughA : EnoughIndexStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughIndexStake (shared.append right) j.epoch.toNat)
    -- The field of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j) :
    -- An accountable index has matching votes from the left finalized epoch on.
    --
    -- Otherwise a tail slashes it.
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state) ((unslashedIndices x.state).filter
          (AccountableAtFrom shared left right a.state.finalizedCheckpoint.epoch.toNat)) +
          2 * (3 * forkDrift (config := config) x j.epoch.toNat + 2 * unregisteredStake x +
            pqEntryBound config x j.epoch.toNat s0) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      left.SlashesAbove j.epoch.toNat s0 ∨ right.SlashesAbove j.epoch.toNat s0 := by
  by_cases fewA : left.SlashesAbove j.epoch.toNat s0
  · exact .inr (.inr (.inl fewA))
  by_cases fewB : right.SlashesAbove j.epoch.toNat s0
  · exact .inr (.inr (.inr fewB))
  by_cases guard : forkGuardAt config x j.epoch.toNat
  · -- Neither tail slashes above `s0`, so the drift at each PQ entry is within the bound.
    have entryA : left.PqEntryDriftWithin j.epoch.toNat (pqEntryBound config x j.epoch.toNat s0) :=
      Run.pqEntryDriftWithin_of_record shared left genesis parameters caps aligned
      twoSlots positive bands activation delay electra settled roomA keysA backlogA below guard
      floor
      guards keptA fewA
    have entryB : right.PqEntryDriftWithin j.epoch.toNat (pqEntryBound config x j.epoch.toNat s0) :=
      Run.pqEntryDriftWithin_of_record shared right genesis parameters caps aligned
      twoSlots positive bands activation delay electra settled roomB keysB backlogB below guard
      floor
      guards keptB fewB
    rcases accountable_safety_across_pq_crossing_of_entry shared left right parameters genesis
        caps aligned twoSlots roomA roomB keysA keysB delays backlogA backlogB j before keptA
        keptB entryA entryB enoughA enoughB field ordered conflict with bounded | hashes
    · exact .inl bounded
    · exact .inr (.inl hashes)
  · -- The a priori drift is then the whole unslashed active stake at `x`.
    have total := forkDrift_eq_stake_of_not_guard shared genesis
      (Run.not_legacyKeyCollision_prefix _ _ keysA) guard
    exact .inl (by omega)

end EthLib.Consensus.DirectSafety
