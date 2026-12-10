module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryCount
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryQueues
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
-- The proofs use the private reading of the unassigned stake as a sum over positions.
import all EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
-- The proofs use the private facts on the validators that the upgrade to PQ migrates.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade

/-!
# The funding rows at the PQ entry state

The stake with no activation epoch and the deposit carry share one deposit allowance.

Along a run they grow by at most the deposit cap for each epoch from that of `x` through `high + 1`.

The funded stake and the deposit carry grow by the cap, the issuance and the other credits.

On a supported branch from Electra, those are within the ceiling of the window.

The stake active only at the previous epoch is within that ceiling too.

The upgrade to PQ keeps each of them or lowers it, so the bounds hold at the PQ entry state.

The stake neither active nor exited there is at most the unassigned stake and a cap per key to come.

So it is within the unassigned bound plus the largest cap per key of the count bound.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Before PQ, the unassigned stake at the end of a run is its unassigned and unpaid resources.

Each validator with no activation epoch had none at the start, and it does not exit first. -/
private theorem unassignedPreStake_le_resources {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u) (early : u.fork < .pq) :
    unassignedPreStake u ≤ ∑ i ∈ Finset.range u.state.validators.data.size,
      if (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
            FAR_FUTURE_EPOCH ∧
          ¬ (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
            FAR_FUTURE_EPOCH ∧
          ((u.state.validators.data[i]?).all fun v =>
            decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true then
        ((u.state.validators.data[i]?).map fun v =>
          max v.effectiveBalance.toNat
            (min ((u.state.balances.data[i]?.map UInt64.toNat).getD 0)
              (withdrawalMaxEffectiveBalance preset u.fork v).toNat)).getD 0
      else 0 := by
  have order := (shared.append head).activationExitOrder genesis early
  have life := head.registryLifecycle (.inl early)
  rw [← unassigned_resources_eq_pre u]
  refine Finset.sum_le_sum fun i _ => ?_
  cases found : u.state.validators.data[i]? with
  | none => simp
  | some v =>
    by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
    · -- The validator had no activation epoch at `x`, since an assigned one stays.
      have candidate : (x.state.validators.data[i]?.map (·.activationEpoch)).getD
          FAR_FUTURE_EPOCH = FAR_FUTURE_EPOCH := by
        cases old : x.state.validators.data[i]? with
        | none => rfl
        | some w =>
          obtain ⟨v', found', kept⟩ := life.validators _ w old
          obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
          by_contra assigned
          exact assigned (by simpa [← kept.activationEpoch (by simpa using assigned)] using pending)
      have ordered := order v (Array.mem_of_getElem? found)
      rw [pending] at ordered
      simp [pending, candidate, ordered, actualBalanceAt]
    · simp [pending]

/-- With 64-bit positions, the stake active in an epoch is a sum over the registry. -/
private theorem activeStake_eq_sum_map {fork : Fork} (s : BeaconState preset fork)
    (indexable : s.RegistryIndexable) (epoch : Epoch) :
    ∑ i ∈ (getActiveValidatorIndices s epoch).toFinset, effectiveAt ⟨fork, s⟩ i.toNat =
      (s.validators.data.toList.map fun v =>
        if isActiveValidator v epoch then v.effectiveBalance.toNat else 0).sum := by
  -- The active indices name the positions that hold a validator active in the epoch.
  have positions : (getActiveValidatorIndices s epoch).toFinset.image UInt64.toNat =
      (Finset.range s.validators.data.size).filter fun k =>
        (s.validators.data[k]?).any fun v => isActiveValidator v epoch := by
    ext k
    simp only [Finset.mem_image, List.mem_toFinset, mem_getActiveValidatorIndices_of_indexable
      indexable, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨v, found, active⟩, rfl⟩
      exact ⟨(Array.getElem?_eq_some_iff.mp found).1, by simp [found, active]⟩
    · rintro ⟨inside, chosen⟩
      have small : k < 2 ^ 64 := Nat.lt_of_lt_of_le inside indexable
      have back : k.toUInt64.toNat = k := Base.Uint64.toNat_toUInt64 small
      obtain ⟨v, found⟩ : ∃ v, s.validators.data[k]? = some v :=
        ⟨_, Array.getElem?_eq_getElem inside⟩
      simp only [found, Option.any_some] at chosen
      exact ⟨k.toUInt64, ⟨v, by rw [back]; exact found, chosen⟩, back⟩
  rw [← Finset.sum_image (f := fun k => effectiveAt ⟨fork, s⟩ k)
    (fun a _ b _ same => UInt64.toNat_inj.mp same), positions, Finset.sum_filter]
  have listed := funding_sum_zipIdx s.validators.data.toList
    (fun v _ => if isActiveValidator v epoch then v.effectiveBalance.toNat else 0)
  rw [← List.zipIdx_map_fst 0 s.validators.data.toList, List.map_map]
  refine Eq.trans ?_ listed.symm
  simp only [Array.length_toList, Array.getElem?_toList]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases found : s.validators.data[k]? with
  | none => simp
  | some v =>
    by_cases active : isActiveValidator v epoch = true <;> simp [found, active, effectiveAt]

/-- The slot that enters PQ moves to a later epoch, since an upgrade is due only at its start. -/
private theorem epoch_lt_of_enterPq {s t : ForkedBeaconState preset}
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) :
    (getCurrentEpoch s.state).toNat < (getCurrentEpoch t.state).toNat := by
  obtain ⟨advanced, advanceOk, upgraded⟩ := bind_ok_iff.mp crossing
  -- The slot ends at the first slot of an epoch, where the upgrade is due.
  have first : t.state.slot % preset.SLOTS_PER_EPOCH = 0 := by
    rw [processUpgrades_slot upgraded]
    by_contra inside
    rw [processUpgrades_of_not_due (upgradeDue_of_not_first inside)] at upgraded
    obtain rfl := Except.ok.inj upgraded
    exact absurd entered (Nat.not_le_of_lt early)
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
  have slotEq : t.state.slot = run.next := by rw [processUpgrades_slot upgraded, advancedEq]
  rw [slotEq] at first
  have epochs := nextSlot_epoch_of_boundary run.next_toNat first
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotEq]
  omega

/-- A run that ends a branch with a step into a later epoch has no events within that epoch.

The run is the part of the branch that starts in the epoch of the end. -/
private theorem events_nil_of_crossing {c : Config} {x r s w : ForkedBeaconState preset}
    {toR : Run c checks x r} {inner : Run c checks r w} {head : Run c checks x s}
    {step : Step c checks s w} (split : head.snoc step = toR.append inner)
    (crossing : (getCurrentEpoch s.state).toNat < (getCurrentEpoch w.state).toNat)
    (same : getCurrentEpoch w.state = getCurrentEpoch r.state) {high : Nat}
    {during : List (BalanceEvent preset)} (replayed : inner.balanceEvents high = .ok during) :
    during = [] := by
  cases inner with
  | nil =>
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at replayed
    exact replayed.symm
  | snoc inner' last =>
    -- The last step of the branch is the step into the later epoch, after the start `r`.
    injection split with middle
    subst middle
    have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps inner'.chainSteps)
    rw [same] at crossing
    omega

/-- A ceiling that grows each step by `f` and `cap` is at least its start plus the growth. -/
private theorem ceiling_accumulates (C f : Nat → Nat) (cap : Nat)
    (grows : ∀ j, C j + f j + cap ≤ C (j + 1)) :
    ∀ k, C 0 + k * cap + ∑ j ∈ Finset.range k, f j ≤ C k
  | 0 => by simp
  | k + 1 => by
    have previous := ceiling_accumulates C f cap grows k
    have step := grows k
    rw [Finset.sum_range_succ, Nat.succ_mul]
    omega

/-- From Electra, the unassigned stake and the deposit carry at the PQ entry state share a bound.

It is their sum at `x`, plus the deposit cap of Gloas for each epoch of the window. -/
theorem unassignedPreStake_add_fundingCarry_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    --
    -- It has at least two slots per epoch.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    unassignedPreStake t + fundingCarry t ≤
      unassignedPreStake x + fundingCarry x + depositCapFor config true * driftHorizon x high := by
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  let head := shared.withoutPq twoSlots before
  let run := (tail.withoutPq twoSlots early).snoc (.slot slot)
  have heze : Fork.hegota < .pq := by decide
  have bound := head.unassigned_assignment_resources genesis.withoutPq run caps aligned electra
    true (fun off => absurd off (by decide))
    (fun late => absurd late (show ¬ Fork.pq ≤ .hegota by decide))
  dsimp only at bound
  have initial := unassigned_resources_eq_pre x
  dsimp only [actualBalanceAt] at initial
  rw [initial] at bound
  have unassigned := unassignedPreStake_le_resources head genesis.withoutPq run heze
  dsimp only at unassigned
  -- The epochs of the run fit the window.
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  have epoch : (getCurrentEpoch pre).toNat ≤ high + 1 := by
    simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window
  have epochs : (getCurrentEpoch pre).toNat - (getCurrentEpoch x.state).toNat + 1 ≤
      driftHorizon x high := by
    change _ ≤ (getCurrentEpoch pre).toNat at later
    unfold driftHorizon
    omega
  have cap : depositCapFor config.withoutPq true = depositCapFor config true := rfl
  have scaled := Nat.mul_le_mul_left (depositCapFor config true) epochs
  rw [unassignedPreStake_upgradeToPq upgraded, fundingCarry_upgradeToPq upgraded]
  simp only [fundingCarry, electra, show Fork.pectra ≤ Fork.hegota by decide, ↓reduceDIte,
    cap] at bound ⊢
  change _ ≤ (getCurrentEpoch pre).toNat at later
  omega

/-- From Electra, the funded stake and the deposit carry at the PQ entry state are within a ceiling.

The ceiling is the last one of the window from `x`, with the churns of Gloas.

It assumes at most `2^40` keys at the PQ entry state, under the guard of the window at `x`. -/
theorem fundedStake_add_fundingCarry_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    fundedStake t + fundingCarry t ≤
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) := by
  have epochCrossing := epoch_lt_of_enterPq crossing early entered
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  subst same
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  let head := shared.withoutPq twoSlots before
  let run := (tail.withoutPq twoSlots early).snoc (.slot slot)
  obtain ⟨genesis', -, -, -, flag, endEpoch, guard', small, pq⟩ := id supported
  -- At the Heze state, the window splits at the start of its epoch.
  have unit := ceiling_unit_of_guardWith head genesis' pq.sharedKeys aligned electra guard'
  obtain ⟨r, toR, inner, events, during, split, eventsOk, duringOk, sameEpoch, -, -, issued⟩ :=
    activeStake_prefix_witnessOn head genesis' run electra true flag pq.1 pq.sharedKeys pq.2.2.1
      high endEpoch guard' aligned unit
      (pq.others genesis' caps aligned electra true twoSlots high guard')
      (fun lead reach leadFlag earlier total read => floor_all_runs_electraWith head genesis'
        parameters caps aligned true guard' electra twoSlots lead leadFlag
        (fun later => (registryGrows_of_chainSteps reach.chainSteps).trans
          (small (Nat.le_trans later (fork_le_of_chainSteps reach.chainSteps))))
        (pq.before lead reach) (by omega) total read)
  -- The slot into the Heze state enters a new epoch, so its epoch has no events before it.
  have epochPre : getCurrentEpoch post = getCurrentEpoch pre := getCurrentEpoch_upgradeToPq upgraded
  have empty := events_nil_of_crossing split
    (by simpa only [epochPre] using epochCrossing) sameEpoch duringOk
  subst empty
  have replayed : run.balanceEvents high = .ok events := by
    rw [split]
    simpa using balanceEvents_append toR inner high eventsOk duringOk
  -- The funding at the Heze state is its start, the deposit churn and the credits of the branch.
  have delay : 2 ≤ config.withoutPq.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat :=
    guard'.2.2.2.2.2.2.2.2.2.1
  have funded := funding_le_ceiling head run genesis' true flag pq.1
    (fun late => absurd late (show ¬ Fork.pq ≤ .hegota by decide)) delay high endEpoch events
    replayed (le_refl _)
  rw [fundingCredit_sum] at funded
  have otherSum := pq.others genesis' caps aligned electra true twoSlots high guard' run flag pq.1
    endEpoch events replayed
  -- The ceiling accumulates the start, the deposit churn and the issuance of each epoch.
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config.withoutPq x high = 0 := by
    simp [preElectraEpochs, notBefore]
  have grows (j : Nat) : stakeCeilingAtWith config.withoutPq true x high j +
      2 * preset.epochIssuanceBeforeAltair (stakeCeilingAtWith config.withoutPq true x high j) +
      depositCapFor config.withoutPq true ≤
        stakeCeilingAtWith config.withoutPq true x high (j + 1) := by
    simp [stakeCeilingAtWith, stakeCeilingWith, zero]
  have base : fundedStake x + previousOnlyStake x + fundingCarry x +
      whistleblowerAllowanceWith preset config.withoutPq true (referenceCount x)
          (scheduledActivationCount x) (unassignedPreStake x)
        (fundingCarry x) (exitedSlashableCount x) (driftHorizon x high) 0 ≤
      stakeCeilingAtWith config.withoutPq true x high 0 := by
    simp only [stakeCeilingAtWith, stakeCeilingWith, zero, Nat.lt_irrefl, ↓reduceIte,
      Nat.le_refl]
  rw [zero] at otherSum
  have accumulated := ceiling_accumulates (stakeCeilingAtWith config.withoutPq true x high)
    (fun j => 2 * preset.epochIssuanceBeforeAltair
      (stakeCeilingAtWith config.withoutPq true x high j))
    (depositCapFor config.withoutPq true) grows
    ((getCurrentEpoch r.state).toNat - (getCurrentEpoch x.state).toNat)
  -- The epoch of the Heze state is at most `high + 1`, so its index is within the window.
  have sameNat := congrArg UInt64.toNat sameEpoch
  have index : (getCurrentEpoch r.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high + 1 := by
    unfold driftHorizon
    omega
  have mono := ceilingAtWith_mono (config := config.withoutPq) electra true high index
  have ceiling : stakeCeilingAtWith config.withoutPq true x high (driftHorizon x high + 1) =
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) :=
    stakeCeilingWith_withoutPq _ _ _ _ _ _ _ _ _ _
  rw [← ceiling, fundingCarry_upgradeToPq upgraded]
  refine (Nat.add_le_add_right (fundedStake_upgradeToPq_le upgraded) _).trans ?_
  rw [sameNat] at funded
  omega

/-- From Electra, the stake active only at the previous epoch of the PQ entry state is bounded.

It is within the last ceiling of the window from `x`, with the churns of Gloas.

It assumes at most `2^40` keys at the PQ entry state, under the guard of the window at `x`. -/
theorem previousOnlyStake_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    previousOnlyStake t ≤ stakeCeilingAtWith config true x high (driftHorizon x high + 1) := by
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  subst same
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  let head := shared.withoutPq twoSlots before
  let run := (tail.withoutPq twoSlots early).snoc (.slot slot)
  have indexable :=
    (run_justified_separated (head.append run) genesis.withoutPq).1.registryIndexable
  -- The stake active at the previous epoch of the Heze state is within its ceiling.
  obtain ⟨-, previous, -⟩ := ceilingFloor_electraWith head run high true supported twoSlots electra
  rw [activeStake_eq_sum_map pre indexable] at previous
  -- The epoch of the Heze state is at most `high + 1`, so its index is within the window.
  have index : ix x ⟨.hegota, pre⟩ ≤ driftHorizon x high + 1 := by
    have endEpoch := supported.2.2.2.2.2.1
    unfold ix driftHorizon
    omega
  have ceiling : stakeCeilingAtWith config.withoutPq true x high (driftHorizon x high + 1) =
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) :=
    stakeCeilingWith_withoutPq _ _ _ _ _ _ _ _ _ _
  refine le_trans ?_ (ceiling ▸ previous.trans (ceilingAtWith_mono electra true high index))
  -- A validator active only at the previous epoch after the upgrade was active there before it.
  have size := upgradeToPq_validators_size upgraded
  have epoch : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, getCurrentEpoch_upgradeToPq upgraded]
  unfold previousOnlyStake
  dsimp only
  rw [epoch]
  refine sum_map_le _ _ _ _ (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem upgraded i (by simpa using h₂) (by simpa using h₁)
  simp only [Array.getElem_toList]
  generalize pre.validators.data[i] = v at holds ⊢
  generalize post.validators.data[i] = w at holds ⊢
  rw [(migrated_facts holds).1]
  by_cases active : isActiveValidator w (getPreviousEpoch pre) = true
  · simp only [migrated_active holds _ active, ↓reduceIte]
    split <;> omega
  · simp [active]

/-- From Electra, the stake neither active nor exited at the PQ entry state is bounded at `x`.

It is the shared bound of the unassigned stake and the deposit carry, plus a cap per counted key.

That count is the keys active at `x` plus the activations of the window through `high + 1`. -/
theorem preActiveStake_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    preActiveStake t ≤
      unassignedPreStake x + fundingCarry x + depositCapFor config true * driftHorizon x high +
        preset.largestEffectiveBalance * (referenceCount x +
          windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
            (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0) := by
  have split := preActiveStake_le_of_run ((shared.append tail).snoc (.slot crossing)) genesis caps
  -- The unassigned stake at `t` is within its shared bound with the deposit carry.
  have unassigned := unassignedPreStake_add_fundingCarry_le_of_enterPq shared tail genesis caps
    aligned twoSlots electra crossing early entered window
  -- The scheduled keys at `t` are within the count bound.
  have scheduled := (Nat.le_add_left _ _).trans (activeCount_add_scheduled_le_of_enterPq shared
    tail genesis caps aligned twoSlots positive electra crossing early entered window)
  have scaled := Nat.mul_le_mul_left preset.largestEffectiveBalance scheduled
  omega

end EthLib.Consensus.DirectSafety
