module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
-- The proof uses the private bound on the effective balance of a slashed validator.
import all EthLib.Consensus.Proofs.StakeMovement
-- The proof uses the private window assignments and their bound.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryCount
-- The proof uses the private bound on the registry size in a window.
import all EthLib.Consensus.Proofs.DirectSafety.IntervalBounds

/-!
# The slashed stake at the PQ entry state

A validator slashed and not yet withdrawable at the PQ entry state was slashed before it.

Either it was already slashed at `x`, and still not withdrawable there, or a block named it.

A validator slashed at `x` keeps its cap, and its effective balance never exceeds that cap.

So the slashed stake at the PQ entry state is at most the caps of those slashed at `x`.

The branch adds the stake of the indices that its blocks name in a slashing.

Those indices are attributable, not slashable in protocol.

Some may already be slashed at `x`, so the two terms can overlap.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The caps of the validators slashed at `x` and not yet withdrawable at its epoch. -/
def slashedCaps (x : ForkedBeaconState preset) : Nat :=
  (x.state.validators.data.toList.map fun v =>
    if v.slashed && decide (getCurrentEpoch x.state < v.withdrawableEpoch) then
      (withdrawalMaxEffectiveBalance preset x.fork v).toNat
    else 0).sum

/-- The effective stake of the validators slashed at `u` and not yet withdrawable at its epoch. -/
def slashedLockedStake (u : ForkedBeaconState preset) : Nat :=
  (u.state.validators.data.toList.map fun v =>
    if v.slashed && decide (getCurrentEpoch u.state < v.withdrawableEpoch) then
      v.effectiveBalance.toNat
    else 0).sum

open Classical in
/-- The effective stake at a state of the indices that pass a test.

Each position is read as a 64-bit index, so it is meant for a registry with 64-bit positions. -/
noncomputable def namedStake {fork : Fork} (s : BeaconState preset fork)
    (named : ValidatorIndex → Prop) : Nat :=
  (s.validators.data.toList.zipIdx.map fun (v, i) =>
    if named (UInt64.ofNat i) then v.effectiveBalance.toNat else 0).sum

/-- From Electra, the slashed stake after a slot is at most the caps at `x` and the stake it names.

The slashed stake is that of the slashed validators not yet withdrawable after the slot.

The second term is the effective stake there of the indices that a block of the branch slashes.

It counts only the indices not slashed at `x`.

That term depends on the branch, so it is not a ceiling read at `x`.

A later outcome charges that term to the accountable side: a tail slashes indices of large stake.

This theorem does not discharge it.

With exits ordered, the slashed exits, with any bound on the exit, are within the left side.

So is the penalised stake.

The slot need not enter PQ. -/
theorem slashedStake_le_of_slot {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, so the caps keep their rule up to `t`.
    (electra : .pectra ≤ x.fork)
    -- The slot after `s` reaches `t`.
    (crossing : advanceSlotAcross config checks s = .ok t) :
    slashedLockedStake t ≤
      slashedCaps x + namedStake t.state fun i =>
        (tail.snoc (.slot crossing)).SlashingEvidenceAt i ∧ ¬ SlashedIndex x.state i := by
  classical
  unfold slashedLockedStake
  let branch := tail.snoc (.slot crossing)
  have kept := branch.exitStep caps
  let xs := x.state.validators.data.toList
  let ts := t.state.validators.data.toList
  have grows : xs.length ≤ ts.length := by simpa [xs, ts] using kept.size
  -- Each sum is a sum over the positions of the registry at `t`.
  have slashedSum : (ts.map fun v =>
      if v.slashed && decide (getCurrentEpoch t.state < v.withdrawableEpoch) then
        v.effectiveBalance.toNat
      else 0).sum = ∑ i ∈ Finset.range ts.length, (ts[i]?.map fun v =>
      if v.slashed && decide (getCurrentEpoch t.state < v.withdrawableEpoch) then
        v.effectiveBalance.toNat
      else 0).getD 0 := by
    rw [← funding_sum_zipIdx ts (fun v _ => _)]
    conv_lhs => rw [← List.zipIdx_map_fst 0 ts, List.map_map]
    rfl
  have capsSum : slashedCaps x = ∑ i ∈ Finset.range ts.length, (xs[i]?.map fun v =>
      if v.slashed && decide (getCurrentEpoch x.state < v.withdrawableEpoch) then
        (withdrawalMaxEffectiveBalance preset x.fork v).toNat
      else 0).getD 0 := by
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_subset_range.mpr grows) ?_)
    · show (xs.map _).sum = _
      rw [← funding_sum_zipIdx xs (fun v _ => _)]
      conv_lhs => rw [← List.zipIdx_map_fst 0 xs, List.map_map]
      rfl
    intro i _ outside
    simp [List.getElem?_eq_none (Nat.le_of_not_lt (Finset.mem_range.not.mp outside))]
  have namedSum : namedStake t.state (fun i =>
        branch.SlashingEvidenceAt i ∧ ¬ SlashedIndex x.state i) =
      ∑ i ∈ Finset.range ts.length, (ts[i]?.map fun v =>
        if branch.SlashingEvidenceAt (UInt64.ofNat i) ∧ ¬ SlashedIndex x.state (UInt64.ofNat i)
        then v.effectiveBalance.toNat
        else 0).getD 0 := by
    unfold namedStake
    convert funding_sum_zipIdx ts fun v i =>
      if branch.SlashingEvidenceAt (UInt64.ofNat i) ∧ ¬ SlashedIndex x.state (UInt64.ofNat i)
      then v.effectiveBalance.toNat else 0
    rename_i entry
    obtain ⟨v, i⟩ := entry
    dsimp only
    split_ifs <;> rfl
  change _ ≤ slashedCaps x + namedStake t.state (fun i =>
    branch.SlashingEvidenceAt i ∧ ¬ SlashedIndex x.state i)
  rw [slashedSum, capsSum, namedSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i inside => ?_
  have small : i < ts.length := Finset.mem_range.mp inside
  obtain ⟨v, fv⟩ : ∃ v, ts[i]? = some v := ⟨_, List.getElem?_eq_getElem small⟩
  simp only [fv, Option.map_some, Option.getD_some]
  by_cases counted : v.slashed && decide (getCurrentEpoch t.state < v.withdrawableEpoch)
  · simp only [counted, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at counted
    obtain ⟨flag, late⟩ := counted
    -- The index fits 64 bits, so it reads back as the position.
    have fits : (UInt64.ofNat i).toNat = i := by
      have indexable := (run_justified_separated ((shared.append tail).snoc (.slot crossing))
        genesis).1.registryIndexable
      have size : t.state.validators.data.size ≤ 2 ^ 64 := indexable
      have : ts.length ≤ 2 ^ 64 := by simpa [ts] using size
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have ft : t.state.validators.data[i]? = some v := by simpa [ts] using fv
    by_cases earlier : SlashedIndex x.state (UInt64.ofNat i)
    · obtain ⟨w, fx, slashedX⟩ := earlier
      rw [fits] at fx
      -- The slashing assigned an exit, so the withdrawable epoch stays as it was at `x`.
      have assigned := run_slashed_exit_assigned shared genesis caps delay i w fx slashedX
      have same := ((kept.withdrawal i w v fx ft).1 slashedX assigned).2.2
      have before : getCurrentEpoch x.state < w.withdrawableEpoch :=
        same ▸ UInt64.lt_of_le_of_lt kept.forward late
      -- The effective balance at `t` is within the cap at `x`.
      have cap := slashed_effective_le_cap shared branch genesis caps (.inl electra) delay fx ft
        slashedX
      have fx' : xs[i]? = some w := by simpa [xs] using fx
      simp only [fx', Option.map_some, Option.getD_some, slashedX, before, decide_true,
        Bool.and_self, ↓reduceIte]
      omega
    · -- An index not slashed at `x` and slashed at `t` was slashed by a block of the branch.
      have evidence := (branch.slashed_evidenceAt (UInt64.ofNat i) v (by rw [fits]; exact ft)
        flag).resolve_left earlier
      simp only [evidence, earlier, not_false_eq_true, and_self, ↓reduceIte]
      omega
  · simp [counted]

/-- The slashed exits within any bound at a state are within its slashed, unwithdrawable stake. -/
theorem slashedExitStake_le_slashed (u : ForkedBeaconState preset) (last : Nat)
    -- Each validator at `u` exits no later than it becomes withdrawable.
    (ordered : ExitsOrdered u.state) :
    slashedExitStake u last ≤
      slashedLockedStake u := by
  unfold slashedLockedStake
  -- An active validator is before its exit, so before its withdrawable epoch.
  refine List.sum_le_sum fun v member => ?_
  have le := ordered v (Array.mem_toList_iff.mp member)
  by_cases active : isActiveValidator v (getCurrentEpoch u.state)
  · have before : getCurrentEpoch u.state < v.withdrawableEpoch := by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      exact UInt64.lt_of_lt_of_le active.2 le
    by_cases flag : v.slashed
    · simp only [flag, before, active, Bool.true_and, decide_true, ↓reduceIte]
      split <;> omega
    · simp [flag]
  · simp [active]

/-- The penalised stake at a state is within its slashed, unwithdrawable stake. -/
theorem slashedUnwithdrawnStake_le_slashed (u : ForkedBeaconState preset) :
    slashedUnwithdrawnStake u ≤
      slashedLockedStake u := by
  unfold slashedLockedStake
  -- Each term of the penalised stake is at most the term of the slashed stake.
  refine List.sum_le_sum fun v _ => ?_
  by_cases flag : v.slashed <;> by_cases late : getCurrentEpoch u.state < v.withdrawableEpoch <;>
    by_cases active : isActiveValidator v (getCurrentEpoch u.state) <;> simp [flag, late, active]

/-- From Electra, the exited unslashed keys still slashable at the PQ entry state are bounded.

The bound is read at `x` and the window.

They are those at `x`, plus the keys active at `x` or activated in the window.

Add the keys unassigned at `x` or created in the window, which the upgrade may exit. -/
theorem exitedSlashableCount_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    exitedSlashableCount t ≤
      exitedSlashableCount x + referenceCount x +
        windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
          (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 +
        x.state.validators.data.toList.countP (fun v => v.activationEpoch == FAR_FUTURE_EPOCH) +
        driftHorizon x high * (preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) := by
  classical
  -- The last term is the registry growth that the registry window of `x` allows.
  have growth : registryWindow x high - x.state.validators.data.size =
      driftHorizon x high * (preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) := by
    unfold registryWindow
    omega
  rw [← growth]
  -- The registry at `t` fits the registry window of `x`.
  have registry := registry_le_window (tail.snoc (.slot crossing)) high window (by omega)
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  have sizes := upgradeToPq_validators_size upgraded
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  let head : Run config.withoutPq checks x ⟨.hegota, pre⟩ :=
    (tail.withoutPq twoSlots early).snoc (.slot slot)
  have endEpoch : (getCurrentEpoch pre).toNat ≤ high + 1 := by
    simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window
  -- Before PQ, the run to `x` derives no legacy keys, so no two of them collide.
  have keys : ¬ LegacyKeyCollision (shared.withoutPq twoSlots before).legacyKeys := by
    rw [Run.legacyKeys_eq_nil _ before]
    simp [LegacyKeyCollision]
  have assignments := windowAssignmentSet_card_le (config := config.withoutPq)
    (shared.withoutPq twoSlots before) genesis.withoutPq head caps aligned electra true
    (fun off => absurd off (by decide)) keys
    (fun late => absurd late (show ¬ Fork.pq ≤ .hegota by decide)) positive endEpoch
  -- The windows read the same deposit cap with and without PQ.
  have same : windowActivationsWith preset config.withoutPq true (referenceCount x)
      (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 =
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
    simp only [windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
    rfl
  rw [same] at assignments
  have upgrade := exitedSlashableCount_upgradeToPq_le upgraded
  have main : exitedSlashableCount (⟨.hegota, pre⟩ : ForkedBeaconState preset) +
      upgradeMovedCount pre ≤ exitedSlashableCount x +
        (windowAssignmentSet x ⟨.hegota, pre⟩).card +
        x.state.validators.data.toList.countP (fun v => v.activationEpoch == FAR_FUTURE_EPOCH) +
        (pre.validators.data.size - x.state.validators.data.size) := by
    have kept := head.exitStep caps
    have life := head.registryLifecycle (.inl (show Fork.hegota < .pq by decide))
    have order := ((shared.withoutPq twoSlots before).append head).activationExitOrder
      genesis.withoutPq (show Fork.hegota < .pq by decide)
    have forward : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch pre).toNat :=
      UInt64.le_iff_toNat_le.mp kept.forward
    unfold exitedSlashableCount upgradeMovedCount
    rw [countP_eq_card_positions, countP_eq_card_positions, countP_eq_card_positions,
      countP_eq_card_positions, ← Nat.card_Ico]
    simp only [Array.length_toList, List.length_zipIdx, List.getElem?_zipIdx,
      Array.getElem?_toList]
    rw [← Finset.card_union_of_disjoint ?disjoint]
    · refine (Finset.card_le_card ?covered).trans (((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)))
      intro i member
      have inside : i < pre.validators.data.size := by
        rcases Finset.mem_union.mp member with chosen | chosen <;>
          exact Finset.mem_range.mp (Finset.mem_filter.mp chosen).1
      obtain ⟨v, fv⟩ : ∃ v, pre.validators.data[i]? = some v :=
        ⟨_, Array.getElem?_eq_getElem inside⟩
      -- The validator is exited and slashable at the Heze state, or its exit is still ahead.
      have cases : (v.slashed = false ∧ v.exitEpoch ≤ getCurrentEpoch pre ∧
          getCurrentEpoch pre < v.withdrawableEpoch) ∨ getCurrentEpoch pre < v.exitEpoch := by
        rcases Finset.mem_union.mp member with chosen | chosen
        · left
          simpa [fv, and_assoc] using (Finset.mem_filter.mp chosen).2
        · right
          have moved := (Finset.mem_filter.mp chosen).2
          simp only [fv, Option.map_some, Option.any_some, upgradeMovesExit, Bool.and_eq_true,
            decide_eq_true_eq] at moved
          exact moved.2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      -- A position past the registry of `x` was created in the window.
      by_cases hx : i < x.state.validators.data.size
      swap
      · exact .inr ⟨Nat.le_of_not_lt hx, inside⟩
      obtain ⟨w, fx⟩ : ∃ w, x.state.validators.data[i]? = some w :=
        ⟨_, Array.getElem?_eq_getElem hx⟩
      obtain ⟨v', fv', cycle⟩ := life.validators i w fx
      rw [Option.some.inj (fv'.symm.trans fv)] at cycle
      -- A validator unassigned at `x` is counted as such.
      by_cases unassigned : w.activationEpoch = FAR_FUTURE_EPOCH
      · exact .inl (.inr ⟨hx, by simp [fx, unassigned]⟩)
      by_cases alive : getCurrentEpoch x.state < w.exitEpoch
      · -- A validator assigned and not exited at `x` is a window assignment.
        refine .inl (.inl (.inr ?_))
        have act := cycle.activationEpoch unassigned
        simp only [windowAssignmentSet, Finset.mem_filter, Finset.mem_range, fv, fx,
          Option.any_some, Option.all_some, bne_iff_ne, ne_eq, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨inside, ⟨by rw [act]; exact unassigned, .inl (order v (Array.mem_of_getElem? fv))⟩,
          .inr alive⟩
      · -- A validator exited at `x` keeps its exit, so the upgrade does not move it.
        have exited : w.exitEpoch ≤ getCurrentEpoch x.state := UInt64.not_lt.mp alive
        have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        have small : (getCurrentEpoch pre).toNat + 1 < 2 ^ 64 := by
          have h₁ := v.withdrawableEpoch.toNat_lt_size
          have h₂ := v.exitEpoch.toNat_lt_size
          have size : UInt64.size = 2 ^ 64 := rfl
          rcases cases with ⟨-, -, late⟩ | late <;>
            have := UInt64.lt_iff_toNat_lt.mp late <;> omega
        have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := fun equal => by
          have := UInt64.le_iff_toNat_le.mp exited
          rw [equal, far] at this
          omega
        have exitSame := cycle.exitEpoch assigned
        obtain ⟨unslashed, -, late⟩ := cases.resolve_right fun late => by
          rw [exitSame] at late
          have := UInt64.lt_iff_toNat_lt.mp late
          have := UInt64.le_iff_toNat_le.mp exited
          omega
        cases flag : w.slashed
        · -- It was unslashed and not withdrawable at `x`, else it would stay withdrawable.
          by_cases due : w.withdrawableEpoch ≤ getCurrentEpoch x.state
          · exfalso
            have wd := (kept.retired i w v fx fv exited flag due).2.2
            rw [wd] at late
            have := UInt64.lt_iff_toNat_lt.mp late
            have := UInt64.le_iff_toNat_le.mp due
            omega
          · refine .inl (.inl (.inl ⟨hx, ?_⟩))
            simp [fx, flag, exited, UInt64.not_le.mp due]
        · -- A slashed validator stays slashed.
          have marked := ((kept.withdrawal i w v fx fv).1 flag assigned).1
          rw [marked] at unslashed
          cases unslashed
    · -- A validator exited at the Heze state is not one whose exit the upgrade moves.
      refine Finset.disjoint_left.mpr fun i exitedMember movedMember => ?_
      obtain ⟨inside, chosen⟩ := Finset.mem_filter.mp exitedMember
      obtain ⟨-, moved⟩ := Finset.mem_filter.mp movedMember
      obtain ⟨v, fv⟩ : ∃ v, pre.validators.data[i]? = some v :=
        ⟨_, Array.getElem?_eq_getElem (Finset.mem_range.mp inside)⟩
      simp only [fv, Option.map_some, Option.any_some, upgradeMovesExit, Bool.and_eq_true,
        decide_eq_true_eq] at chosen moved
      exact absurd chosen.1.2 (UInt64.not_le.mpr moved.2)
  simp only at registry
  omega

end EthLib.Consensus.DirectSafety
