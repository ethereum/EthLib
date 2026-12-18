module

public import EthLib.Consensus.Proofs.DirectSafety.Attestations
public import EthLib.Consensus.Proofs.Transition.BuilderDebt
import EthLib.Consensus.Proofs.ProposerSlots
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Proposers
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.AttestationAccepted
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
import EthLib.Consensus.Proofs.Transition.TargetSlots
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradePq.BuilderPayments

/-!
# Proofs: the weight of a builder payment comes from same-slot votes for its block

From Gloas, a block's attesters of its own slot weigh the payment of its bid.

Along a run, that weight grows only by validators that cast such a vote in a block of the run.

[EIP-7732] adds the payments and their weights.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The weight of the payment of the block at a slot, zero outside the window or before Gloas. -/
def ForkedBeaconState.slotPaymentWeight (forked : ForkedBeaconState preset) (slot : Slot) : Nat :=
  if gloas : .glamsterdam ≤ forked.fork then
    -- The window holds the payments of the blocks of the previous and the current epoch.
    --
    -- A private reader below repeats this match on one fork, equal to it by definition.
    match slotPaymentPosition forked.state slot with
    | some position => (paymentAt forked.state gloas position.toNat).weight.toNat
    | none => 0
  else 0

/-! ## The weight and the flags of the payment of a slot -/

/-- From Gloas, the weight of the payment of the block at a slot, or zero outside the window. -/
private def weightAt {fork : Fork} (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (slot : Slot) : Nat :=
  match slotPaymentPosition state slot with
  | some position => (paymentAt state gloas position.toNat).weight.toNat
  | none => 0

private theorem slotPaymentWeight_eq (forked : ForkedBeaconState preset) (slot : Slot)
    (gloas : .glamsterdam ≤ forked.fork) :
    forked.slotPaymentWeight slot = weightAt forked.state gloas slot := by
  simp only [ForkedBeaconState.slotPaymentWeight, gloas, ↓reduceDIte]
  rfl

private theorem slotPaymentWeight_of_not (forked : ForkedBeaconState preset) (slot : Slot)
    (early : ¬.glamsterdam ≤ forked.fork) : forked.slotPaymentWeight slot = 0 := by
  simp only [ForkedBeaconState.slotPaymentWeight, early, ↓reduceDIte]

/-- The half of the window that holds the payment of a slot: current, previous, or none. -/
private def paymentSide {fork : Fork} (state : BeaconState preset fork) (slot : Slot) :
    Option Bool :=
  if computeEpochAtSlot preset slot = getCurrentEpoch state then some true
  else if computeEpochAtSlot preset slot = getPreviousEpoch state then some false else none

/-- A validator with a nonzero byte of flags in the epoch of a slot, inside the registry. -/
private def Marked {fork : Fork} (state : BeaconState preset fork) (slot : Slot)
    (v : ValidatorIndex) : Prop :=
  ∀ (altair : .altair ≤ fork) (current : Bool), paymentSide state slot = some current →
    (recentParticipation state altair current).data[v.toNat]? ≠ some 0 ∧
      v.toNat < state.validators.data.size

private theorem paymentSide_congr {fork : Fork} {state after : BeaconState preset fork}
    (epoch : getCurrentEpoch after = getCurrentEpoch state) (slot : Slot) :
    paymentSide after slot = paymentSide state slot := by
  unfold paymentSide getPreviousEpoch
  rw [epoch]

/-- A step that rewrites payments never raises the weight of a slot. -/
private theorem weightAt_le_of_writes {fork : Fork} {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (writes : PaymentWrites state after gloas) (slot : Slot) :
    weightAt after gloas slot ≤ weightAt state gloas slot := by
  unfold weightAt
  rw [slotPaymentPosition_congr writes.slot]
  split
  · rename_i position _
    rcases writes.each position.toNat with same | empty | ⟨-, zero⟩
    · rw [same]
    · rw [empty]
      exact Nat.zero_le _
    · rw [zero]
      exact Nat.zero_le _
  · exact Nat.le_refl _

/-- A step that keeps the builder fields keeps the weight of each slot. -/
private theorem weightAt_of_frame {fork : Fork} {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (frame : BuilderFrame state after) (slot : Slot) :
    weightAt after gloas slot = weightAt state gloas slot := by
  unfold weightAt
  rw [slotPaymentPosition_congr frame.slot]
  split
  · rw [frame.paymentAt]
  · rfl

/-- A block frame keeps each marked validator marked. -/
private theorem Marked.of_blockFrame {fork : Fork} {state after : BeaconState preset fork}
    (frame : BlockFrame state after) {slot : Slot} {v : ValidatorIndex}
    (marked : Marked state slot v) : Marked after slot v := by
  intro altair current side
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  rw [paymentSide_congr epoch] at side
  obtain ⟨flagged, inside⟩ := marked altair current side
  refine ⟨fun zero => ?_, Nat.lt_of_lt_of_le inside frame.registryGrows⟩
  have kept := frame.flags altair v.toNat 0
  cases current
  · rcases kept.1 zero with old | ⟨-, late⟩
    · exact flagged old
    · omega
  · rcases kept.2 zero with old | ⟨-, late⟩
    · exact flagged old
    · omega

/-! ## Positions in the window -/

/-- Two slots with the same payment position are the same slot, with no bound on epoch slots. -/
private theorem slot_eq_of_slotPaymentPosition {fork : Fork} {state : BeaconState preset fork}
    {first second : Slot} {position : UInt64}
    (atFirst : slotPaymentPosition state first = some position)
    (atSecond : slotPaymentPosition state second = some position) : first = second := by
  have positive := preset.slotsPerEpoch_toNat_pos
  have previous := getPreviousEpoch_toNat state
  have current := getCurrentEpoch_toNat state
  have epochNat : ∀ slot : Slot, (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := fun slot => by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- A slot of a current epoch other than the first one is past a whole epoch.
  have past : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch state →
      computeEpochAtSlot preset slot ≠ getPreviousEpoch state →
      preset.SLOTS_PER_EPOCH.toNat + slot.toNat % preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat := by
    intro slot here apart
    have one : 1 ≤ slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      have hereNat := congrArg UInt64.toNat here
      have apartNat : (computeEpochAtSlot preset slot).toNat ≠ (getPreviousEpoch state).toNat :=
        fun same => apart (UInt64.toNat_inj.mp same)
      rw [epochNat] at hereNat apartNat
      omega
    have split := Nat.div_add_mod slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have := Nat.le_mul_of_pos_right preset.SLOTS_PER_EPOCH.toNat one
    omega
  have equal : ∀ a b : Slot, computeEpochAtSlot preset a = computeEpochAtSlot preset b →
      a.toNat % preset.SLOTS_PER_EPOCH.toNat = b.toNat % preset.SLOTS_PER_EPOCH.toNat →
      a = b := by
    intro a b epochs offsets
    have divs := congrArg UInt64.toNat epochs
    rw [epochNat, epochNat] at divs
    apply UInt64.toNat_inj.mp
    rw [← Nat.div_add_mod a.toNat preset.SLOTS_PER_EPOCH.toNat,
      ← Nat.div_add_mod b.toNat preset.SLOTS_PER_EPOCH.toNat, divs, offsets]
  have firstBelow := Nat.mod_lt first.toNat positive
  have secondBelow := Nat.mod_lt second.toNat positive
  have firstSmall := first.toNat_lt
  have secondSmall := second.toNat_lt
  have epochSmall := preset.SLOTS_PER_EPOCH.toNat_lt
  unfold slotPaymentPosition at atFirst atSecond
  simp only at atFirst atSecond
  split at atFirst <;> rename_i firstCurrent
  · split at atSecond <;> rename_i secondCurrent
    · -- Both are of the current epoch.
      have same := congrArg UInt64.toNat
        ((Option.some.inj atFirst).trans (Option.some.inj atSecond).symm)
      simp only [UInt64.toNat_add, UInt64.toNat_mod] at same
      exact equal first second (firstCurrent.trans secondCurrent.symm) (by omega)
    · split at atSecond <;> rename_i secondPrevious
      · -- The first is in the second half, without a wrap, and the second in the first half.
        have room := past first firstCurrent (fun same => secondCurrent (by
          rw [secondPrevious, ← same, firstCurrent]))
        have same := congrArg UInt64.toNat
          ((Option.some.inj atFirst).trans (Option.some.inj atSecond).symm)
        simp only [UInt64.toNat_add, UInt64.toNat_mod] at same
        rw [Nat.mod_eq_of_lt (a := preset.SLOTS_PER_EPOCH.toNat +
          first.toNat % preset.SLOTS_PER_EPOCH.toNat) (by omega)] at same
        omega
      · cases atSecond
  · split at atFirst <;> rename_i firstPrevious
    · split at atSecond <;> rename_i secondCurrent
      · have room := past second secondCurrent (fun same => firstCurrent (by
          rw [firstPrevious, ← same, secondCurrent]))
        have same := congrArg UInt64.toNat
          ((Option.some.inj atFirst).trans (Option.some.inj atSecond).symm)
        simp only [UInt64.toNat_add, UInt64.toNat_mod] at same
        rw [Nat.mod_eq_of_lt (a := preset.SLOTS_PER_EPOCH.toNat +
          second.toNat % preset.SLOTS_PER_EPOCH.toNat) (by omega)] at same
        omega
      · split at atSecond <;> rename_i secondPrevious
        · -- Both are of the previous epoch.
          have same := congrArg UInt64.toNat
            ((Option.some.inj atFirst).trans (Option.some.inj atSecond).symm)
          simp only [UInt64.toNat_mod] at same
          exact equal first second (firstPrevious.trans secondPrevious.symm) same
        · cases atSecond
    · cases atFirst

/-- The position and the half of the window of the slot of an attestation. -/
private theorem slotPaymentPosition_of_attestation {fork : Fork}
    {state : BeaconState preset fork} {data : AttestationData}
    -- The target is the previous or the current epoch.
    (recent : data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target is the epoch of the slot.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot) :
    -- The position is the index of the slot in its epoch, one epoch later for a current target.
    slotPaymentPosition state data.slot =
        some ((if (data.target.epoch == getCurrentEpoch state) = true then
          preset.SLOTS_PER_EPOCH else 0) + data.slot % preset.SLOTS_PER_EPOCH) ∧
      -- The half of the window is the current one exactly for a current target.
      paymentSide state data.slot = some (data.target.epoch == getCurrentEpoch state) := by
  unfold slotPaymentPosition paymentSide
  rw [← slotEpoch]
  by_cases here : data.target.epoch = getCurrentEpoch state
  · simp [here]
  · have previous : data.target.epoch = getPreviousEpoch state := recent.resolve_right here
    rw [previous] at here ⊢
    simp [here]

/-! ## One attestation -/

/-- From Gloas, an attestation weighs the payment of a slot only by its new same-slot attesters. -/
private theorem attestation_weight {fork : Fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {mid next : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    -- The attestation takes `mid` to `next`.
    (computed : processAttestation config checks mid parentSlot attestation = .ok next)
    {slot : Slot} {weight : ValidatorIndex → Nat} {bound : Nat}
    {voters : Finset ValidatorIndex}
    -- Each validator outside the voters has an effective balance at most its weight.
    (balances : ∀ (i : ValidatorIndex) (validator : Validator), i ∉ voters →
      mid.validators.data[i.toNat]? = some validator →
        validator.effectiveBalance.toNat ≤ weight i)
    -- The payment of the slot weighs at most `bound` plus the weight of the voters.
    (le : weightAt mid gloas slot ≤ bound + Models.stake weight voters)
    -- Each voter has a nonzero byte of flags in the epoch of the slot, inside the registry.
    (marked : ∀ v ∈ voters, Marked mid slot v) :
    -- The voters grow to a set `voters'`.
    ∃ voters' : Finset ValidatorIndex, voters ⊆ voters' ∧
      -- Each voter is an old voter, or the attestation has attesters `attesters`.
      (∀ i ∈ voters', i ∈ voters ∨
        ((∃ attesters, getAttestingIndices config mid attestation = .ok attesters ∧
          -- The new voter is among `attesters`.
          i ∈ attesters) ∧
          -- The attestation is at the slot.
          attestation.data.slot = slot ∧
          -- The attestation is for the block of its own slot.
          isAttestationSameSlot mid attestation.data = .ok true ∧
          -- The new voter is inside the registry.
          i.toNat < mid.validators.data.size)) ∧
      -- The payment of the slot weighs at most `bound` plus the weight of `voters'`.
      weightAt next gloas slot ≤ bound + Models.stake weight voters' ∧
      -- Each voter keeps a nonzero byte of flags in the epoch of the slot.
      ∀ v ∈ voters', Marked next slot v := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have final : _ = Except.ok run.result := run.weighedOk gloas
  have folded := run.foldedOk
  have raisedOk := run.raisedOk
  obtain ⟨position, side⟩ := slotPaymentPosition_of_attestation run.recentOk run.slotEpochOk
  generalize (attestation.data.target.epoch == getCurrentEpoch mid) = current
    at final folded raisedOk position side
  obtain ⟨-, kept⟩ := foldlM_addAttesterFlags_zero folded
  obtain ⟨raisedInside, -, raisedEq⟩ := increaseBalance_eq_ok_iff.mp raisedOk
  have shaped := recordPaymentWeight_eq final
  -- The weighing keeps the registry, the slot and the roots, and writes one list of flags.
  have raisedValidators : run.raised.validators = mid.validators := by
    rw [raisedEq]
    cases current <;> rfl
  have raisedPayments : run.raised.builderPendingPayments = mid.builderPendingPayments := by
    rw [raisedEq]
    cases current <;> rfl
  have raisedSlot : run.raised.slot = mid.slot := by
    rw [raisedEq]
    cases current <;> rfl
  have raisedRoots : run.raised.blockRoots = mid.blockRoots := by
    rw [raisedEq]
    cases current <;> rfl
  have nextValidators : run.result.validators = mid.validators := by
    rw [shaped]
    exact raisedValidators
  have flags : ∀ epoch, recentParticipation run.result altair epoch =
      if epoch = current then run.updated else recentParticipation mid altair epoch := by
    intro epoch
    rw [shaped, raisedEq]
    cases current <;> cases epoch <;> rfl
  have epochNext : getCurrentEpoch run.result = getCurrentEpoch mid := by
    simp only [getCurrentEpoch]
    rw [shaped]
    exact congrArg (computeEpochAtSlot preset) raisedSlot
  have sideNext := paymentSide_congr epochNext slot
  have positionNext := slotPaymentPosition_congr_epoch
    (by simpa only [getCurrentEpoch_toNat] using congrArg UInt64.toNat epochNext) slot
  -- A byte of flags that is not zero stays so.
  have keep : ∀ v, Marked mid slot v → Marked run.result slot v := by
    intro v held altair' epoch sideAt
    rw [sideNext] at sideAt
    obtain ⟨flagged, inside⟩ := held altair' epoch sideAt
    refine ⟨fun zero => ?_, by rw [nextValidators]; exact inside⟩
    rw [flags] at zero
    split at zero
    · subst epoch
      exact flagged (by cases current <;> exact kept v.toNat zero)
    · exact flagged zero
  -- Outside the window the weight is zero, so no voter is needed.
  cases located : slotPaymentPosition mid slot with
  | none =>
    refine ⟨voters, subset_rfl, fun i member => .inl member, ?_,
      fun v member => keep v (marked v member)⟩
    simp only [weightAt, positionNext, located]
    exact Nat.zero_le _
  | some here =>
  have weightMid : weightAt mid gloas slot = (paymentAt mid gloas here.toNat).weight.toNat := by
    simp only [weightAt, located]
  have weightNext : weightAt run.result gloas slot =
      (paymentAt run.result gloas here.toNat).weight.toNat := by
    simp only [weightAt, positionNext, located]
  by_cases target : here.toNat = attestationPaymentPosition preset current attestation.data.slot
  swap
  · -- Another payment is weighed, so this one keeps its weight.
    refine ⟨voters, subset_rfl, fun i member => .inl member, ?_,
      fun v member => keep v (marked v member)⟩
    rw [weightNext, paymentAt_recordPaymentWeight_other final target]
    simpa only [paymentAt, raisedPayments, weightMid] using le
  -- The weighed payment is that of the slot, so the attestation is for the slot.
  have sameSlot : attestation.data.slot = slot :=
    slot_eq_of_slotPaymentPosition
      (position.trans (congrArg some (UInt64.toNat_inj.mp target.symm))) located
  subst sameSlot
  -- The weighing reads the payment and whether the vote is for the block of its slot.
  have inside : attestationPaymentPosition preset current attestation.data.slot <
      (run.raised.builderPendingPayments gloas).elements.size := by
    have copy := final
    unfold recordPaymentWeight at copy
    dsimp only at copy
    split at copy
    · assumption
    · cases copy
  obtain ⟨same, sameOk⟩ := recordPaymentWeight_sameSlot final
  have found : (run.raised.builderPendingPayments gloas)[
      attestationPaymentPosition preset current attestation.data.slot]? =
      some (run.raised.builderPendingPayments gloas).elements[
        attestationPaymentPosition preset current attestation.data.slot] := by
    rw [Serialization.Ssz.RootedVector.getElem?_eq]
    exact Vector.getElem?_eq_getElem inside
  obtain ⟨weighed, weighedAt, weighedEq⟩ := recordPaymentWeight_weight final sameOk found
  have before : (paymentAt mid gloas here.toNat).weight.toNat =
      ((run.raised.builderPendingPayments gloas).elements[
        attestationPaymentPosition preset current attestation.data.slot]).weight.toNat := by
    simp only [paymentAt, target, ← raisedPayments, Vector.getElem?_eq_getElem inside,
      Option.getD_some]
  have after : (paymentAt run.result gloas here.toNat).weight.toNat = weighed.toNat := by
    rw [Serialization.Ssz.RootedVector.getElem?_eq] at weighedAt
    simp only [paymentAt, target, weighedAt, Option.getD_some]
  rw [weightNext, after, weighedEq]
  rw [weightMid, before] at le
  split
  swap
  · -- The payment keeps its weight.
    exact ⟨voters, subset_rfl, fun i member => .inl member, by omega,
      fun v member => keep v (marked v member)⟩
  rename_i weighs
  obtain ⟨rfl, -⟩ := weighs
  have sameMid : isAttestationSameSlot mid attestation.data = .ok true := by
    rw [← isAttestationSameSlot_congr raisedSlot raisedRoots]
    exact sameOk
  -- The new attesters: no flag in the epoch before, and a flag after.
  let participation := if current = true then mid.currentEpochParticipation altair
    else mid.previousEpochParticipation altair
  let fresh := fun index : ValidatorIndex =>
    participation.data[index.toNat]? = some 0 ∧ run.updated.data[index.toNat]? ≠ some 0
  let gained := run.attesters.toFinset.filter fresh
  have nodup : run.attesters.Nodup := (getAttestingIndices_nodup run.attestersOk).of_map _
  -- A voter already has a flag, so it is not new.
  have apart : Disjoint voters gained := by
    rw [Finset.disjoint_left]
    intro v member gainedMember
    obtain ⟨flagged, -⟩ := marked v member altair current side
    exact flagged (by cases current <;> exact (Finset.mem_filter.mp gainedMember).2.1)
  -- Each new attester weighs its effective balance, at most its weight.
  have sum : (run.attesters.map fun index =>
      if fresh index then
        ((run.raised.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
      else 0).sum ≤ Models.stake weight gained := by
    rw [← List.sum_toFinset _ nodup, ← Finset.sum_filter]
    refine Finset.sum_le_sum fun index member => ?_
    rw [raisedValidators]
    cases read : mid.validators.data[index.toNat]? with
    | none => exact Nat.zero_le _
    | some validator =>
      exact balances index validator (Finset.disjoint_right.mp apart member) read
  have stakeUnion : Models.stake weight (voters ∪ gained) =
      Models.stake weight voters + Models.stake weight gained :=
    Finset.sum_union apart
  -- A new attester is in the registry.
  have registered : ∀ v ∈ gained, v.toNat < mid.validators.data.size := fun v new =>
    lt_size_of_getAttestingIndices run.attestersOk v
      (List.mem_toFinset.mp (Finset.mem_filter.mp new).1)
  refine ⟨voters ∪ gained, Finset.subset_union_left, fun i member => ?_, ?_, fun v member => ?_⟩
  · rcases Finset.mem_union.mp member with old | new
    · exact .inl old
    · exact .inr ⟨⟨run.attesters, run.attestersOk,
        List.mem_toFinset.mp (Finset.mem_filter.mp new).1⟩, rfl, sameMid, registered i new⟩
  · rw [stakeUnion, ← Nat.add_assoc]
    exact Nat.add_le_add le sum
  · rcases Finset.mem_union.mp member with old | new
    · exact keep v (marked v old)
    obtain ⟨-, -, gainedFlag⟩ := Finset.mem_filter.mp new
    -- A new attester has a flag after.
    intro altair' epoch sideAt
    rw [sideNext, side, Option.some.injEq] at sideAt
    subst sideAt
    refine ⟨?_, by rw [nextValidators]; exact registered v new⟩
    rw [flags, ite_eq_left rfl]
    exact gainedFlag

/-! ## The attestations of a block -/

/-- From Gloas, the attestations of a block weigh the payment of a slot only by its voters. -/
private theorem attestations_weight {fork : Fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {pre first : BeaconState preset fork} {block : BeaconBlock preset fork} {parentSlot : Slot}
    {slot : Slot} {weight : ValidatorIndex → Nat} {bound : Nat} {initial : Finset ValidatorIndex}
    -- The state `first` reads the attesters of each attestation of the block as `pre` does.
    (indices : ∀ attestation ∈ block.body.attestations.data,
      getAttestingIndices config first attestation = getAttestingIndices config pre attestation)
    -- The state `first` has the registry size of `pre`.
    (sized : first.validators.data.size = pre.validators.data.size)
    -- In `first`, each validator outside `initial` has an effective balance at most its weight.
    (balances : ∀ (i : ValidatorIndex) (validator : Validator), i ∉ initial →
      first.validators.data[i.toNat]? = some validator →
        validator.effectiveBalance.toNat ≤ weight i) :
    -- Take some attestations of the block.
    ∀ (attestations : List (Attestation preset fork)),
      (∀ attestation ∈ attestations, attestation ∈ block.body.attestations.data) →
      -- Take states `mid` and `last`, and some voters.
      ∀ {mid last : BeaconState preset fork} {voters : Finset ValidatorIndex},
        -- The state `mid` has the registry of `first`.
        mid.validators = first.validators →
        -- The state `mid` has the RANDAO mixes of `first`.
        mid.randaoMixes = first.randaoMixes →
        -- The state `mid` has the slot of `pre`.
        mid.slot = pre.slot →
        -- The state `mid` has the block roots of `pre`.
        mid.blockRoots = pre.blockRoots →
        -- The attestations take `mid` to `last`.
        attestations.foldlM (processAttestation config checks · parentSlot ·) mid = .ok last →
        -- The payment of the slot weighs at most `bound` plus the weight of the voters.
        weightAt mid gloas slot ≤ bound + Models.stake weight voters →
        -- Each voter has a nonzero byte of flags in the epoch of the slot, inside the registry.
        (∀ v ∈ voters, Marked mid slot v) →
        -- The voters include `initial`.
        initial ⊆ voters →
        -- The voters change to a set `voters'`.
        ∃ voters' : Finset ValidatorIndex,
          -- Each voter is an old voter, or casts a vote of the block, read in `pre`.
          (∀ i ∈ voters', i ∈ voters ∨ ∃ data, (i, data) ∈ blockVotes config pre block ∧
            -- The vote is at the slot.
            data.slot = slot ∧
            -- The vote is for the block of its own slot.
            isAttestationSameSlot pre data = .ok true ∧
            -- The new voter is inside the registry.
            i.toNat < pre.validators.data.size) ∧
          -- The payment of the slot weighs at most `bound` plus the weight of `voters'`.
          weightAt last gloas slot ≤ bound + Models.stake weight voters' ∧
          -- Each voter is marked in the epoch of the slot.
          ∀ v ∈ voters', Marked last slot v
  | [], _, _, _, voters, _, _, _, _, folded, le, marked, _ => by
    cases folded
    exact ⟨voters, fun _ member => .inl member, le, marked⟩
  | attestation :: rest, inBlock, mid, last, voters, validators, mixes, slotEq, roots, folded,
      le, marked, within => by
    rw [List.foldlM_cons] at folded
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp folded
    obtain ⟨gained, grown, gainedFrom, gainedLe, gainedMarked⟩ := attestation_weight
      (gloas := gloas) nextOk (fun i validator outside found =>
        balances i validator (fun member => outside (within member))
          (by rwa [validators] at found))
      le marked
    have registry := processAttestation_registry nextOk
    have inputs := payloadInputs_processAttestation nextOk
    obtain ⟨final, finalFrom, finalLe, finalMarked⟩ :=
      attestations_weight indices sized balances rest
        (fun other member => inBlock other (List.mem_cons_of_mem _ member))
        (registry.1.trans validators) (registry.2.trans mixes) (inputs.slot.trans slotEq)
        (inputs.blockRoots.trans roots) restOk gainedLe gainedMarked (within.trans grown)
    refine ⟨final, fun i member => ?_, finalLe, finalMarked⟩
    rcases finalFrom i member with old | voted
    · rcases gainedFrom i old with
        older | ⟨⟨attesters, attestersOk, attests⟩, slotIs, same, inside⟩
      · exact .inl older
      -- The vote of the attestation is one that the block casts in the state before it.
      have here := List.mem_cons_self (a := attestation) (l := rest)
      refine .inr ⟨attestation.data, ⟨attestation, inBlock attestation here, rfl, attesters, ?_,
        attests⟩, slotIs, ?_, by rwa [validators, sized] at inside⟩
      · rw [← indices attestation (inBlock attestation here),
          ← getAttestingIndices_eq_of_eq (congrArg (·.data) validators)
            (congrArg (·.elements) mixes)]
        exact attestersOk
      · rw [← isAttestationSameSlot_congr slotEq roots]
        exact same
    · exact .inr voted

/-! ## A block -/

/-- A step of a block before its attestations that keeps the effective balances.

It never shrinks the registry, and it rewrites payments without adding weight. -/
private def InputStep {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (state after : BeaconState preset fork) : Prop :=
  EffectiveKept state after ∧ state.validators.data.size ≤ after.validators.data.size ∧
    PaymentWrites state after gloas

/-- From Gloas, the steps of a block before its operations keep the effective balances.

They rewrite payments without adding weight. -/
private theorem inputStepLaws {fork : Fork} (gloas : .glamsterdam ≤ fork) :
    BlockInputLaws config checks (InputStep (preset := preset) gloas) where
  refl state := ⟨EffectiveKept.refl state, Nat.le_refl _, PaymentWrites.refl state gloas⟩
  trans one two :=
    ⟨EffectiveKept.trans one.1 two.1 one.2.1, Nat.le_trans one.2.1 two.2.1, one.2.2.trans two.2.2⟩
  parentPayload ok := by
    obtain ⟨kept, size⟩ := effectiveKept_parentPayload ok
    exact ⟨kept, Nat.le_of_eq size.symm, (payloadInputs_processParentExecutionPayload ok).slot,
      fun position => (paymentAt_processParentExecutionPayload ok position).imp_right .inl⟩
  header ok := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
    exact ⟨effectiveKept_data, Nat.le_refl _, rfl, fun _ => .inl rfl⟩
  execution ok := by
    have validators := processBlockExecution_validators ok
    obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
    -- The withdrawals keep the payments, and the bid writes one of no weight.
    have withdrawnOk := run.withdrawnOk (Nat.le_trans (by decide) gloas)
    have biddedOk := run.bidOk gloas
    have withdrawn : PaymentWrites _ run.withdrawn gloas :=
      ⟨(payloadInputs_processWithdrawals withdrawnOk).slot, fun position =>
        .inl (by simp only [paymentAt, processWithdrawals_payments gloas withdrawnOk])⟩
    have bidded : PaymentWrites run.withdrawn run.result gloas :=
      ⟨(payloadInputs_processExecutionPayloadBid biddedOk).slot, fun position =>
        (paymentAt_processExecutionPayloadBid biddedOk position).imp_right .inr⟩
    exact ⟨effectiveKept_data (congrArg (·.data) validators),
      Nat.le_of_eq (congrArg (·.data.size) validators).symm, withdrawn.trans bidded⟩
  randao ok := by
    obtain ⟨_, rfl⟩ := processRandao_eq ok
    exact ⟨effectiveKept_data, Nat.le_refl _, rfl, fun _ => .inl rfl⟩
  eth1 ok := by
    obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
    rw [← rest]
    exact ⟨effectiveKept_data, Nat.le_refl _, rfl, fun _ => .inl rfl⟩

/-- A step of the slashings of a block: it keeps the effective balances and the registry size.

It rewrites payments without adding weight, and it is a block frame. -/
private def SlashStep {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (state after : BeaconState preset fork) : Prop :=
  EffectiveKept state after ∧ after.validators.data.size = state.validators.data.size ∧
    PaymentWrites state after gloas ∧ BlockFrame state after

private theorem SlashStep.refl {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (state : BeaconState preset fork) : SlashStep gloas state state :=
  ⟨EffectiveKept.refl state, rfl, PaymentWrites.refl state gloas, BlockFrame.refl state⟩

private theorem SlashStep.trans {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {first second third : BeaconState preset fork} (one : SlashStep gloas first second)
    (two : SlashStep gloas second third) : SlashStep gloas first third :=
  ⟨EffectiveKept.trans one.1 two.1 (Nat.le_of_eq one.2.1.symm), two.2.1.trans one.2.1,
    one.2.2.1.trans two.2.2.1, one.2.2.2.trans two.2.2.2⟩

/-- A state that keeps the effective balances and the registry size keeps their bound. -/
private theorem balances_of_kept {fork : Fork} {state after : BeaconState preset fork}
    {weight : ValidatorIndex → Nat} {allowed : ValidatorIndex → Prop}
    -- The effective balances stay.
    (kept : EffectiveKept state after)
    -- The registry size stays.
    (size : after.validators.data.size = state.validators.data.size)
    -- In `state`, each allowed validator has an effective balance at most its weight.
    (balances : ∀ (i : ValidatorIndex) (validator : Validator), allowed i →
      state.validators.data[i.toNat]? = some validator →
        validator.effectiveBalance.toNat ≤ weight i)
    -- The validator `i` is allowed.
    (i : ValidatorIndex) (validator : Validator) (permitted : allowed i)
    -- The registry of `after` holds `validator` at `i`.
    (found : after.validators.data[i.toNat]? = some validator) :
    -- The effective balance of that validator is at most its weight.
    validator.effectiveBalance.toNat ≤ weight i := by
  obtain ⟨inside, -⟩ := Array.getElem?_eq_some_iff.mp found
  have same := kept i.toNat (size ▸ inside)
  obtain ⟨old, oldFound⟩ : ∃ old, state.validators.data[i.toNat]? = some old :=
    ⟨_, Array.getElem?_eq_getElem (size ▸ inside)⟩
  simp only [effectiveAt, found, oldFound, Option.map_some, Option.getD_some] at same
  rw [same]
  exact balances i old permitted oldFound

/-- From Gloas, a block weighs the payment of a slot only by same-slot votes for the slot. -/
private theorem block_weight
    -- The ring of RANDAO mixes spans more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Gloas or later.
    {fork : Fork} (gloas : .glamsterdam ≤ fork) {engine : ExecutionEngine preset fork}
    {pre post : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `pre` to `post`.
    (computed : processBlock config checks engine pre block = .ok post)
    {slot : Slot} {weight : ValidatorIndex → Nat} {bound : Nat}
    {voters : Finset ValidatorIndex}
    -- Each validator outside the voters has an effective balance at most its weight.
    (balances : ∀ (i : ValidatorIndex) (validator : Validator), i ∉ voters →
      pre.validators.data[i.toNat]? = some validator →
        validator.effectiveBalance.toNat ≤ weight i)
    -- The payment of the slot weighs at most `bound` plus the weight of the voters.
    (le : weightAt pre gloas slot ≤ bound + Models.stake weight voters)
    -- Each voter has a nonzero byte of flags in the epoch of the slot, inside the registry.
    (marked : ∀ v ∈ voters, Marked pre slot v) :
    -- The voters change to a set `voters'`.
    ∃ voters' : Finset ValidatorIndex,
      -- Each voter is an old voter, or casts a vote of the block, read in `pre`.
      (∀ i ∈ voters', i ∈ voters ∨ ∃ data, (i, data) ∈ blockVotes config pre block ∧
        -- The vote is at the slot.
        data.slot = slot ∧
        -- The vote is for the block of its own slot.
        isAttestationSameSlot pre data = .ok true ∧
        -- The new voter is inside the registry.
        i.toNat < pre.validators.data.size) ∧
      -- The payment of the slot weighs at most `bound` plus the weight of `voters'`.
      weightAt post gloas slot ≤ bound + Models.stake weight voters' ∧
      -- Each voter is marked in the epoch of the slot.
      ∀ v ∈ voters', Marked post slot v := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have started := OperationsInput.of_run run.input
  obtain ⟨ops, opsEq⟩ := processOperations_steps_of_gloas gloas run.operatedOk
  -- Up to the attestations, a block keeps the balances, adds no weight and is a block frame.
  have input := (inputStepLaws (config := config) (checks := checks) gloas).walk started
  have slashed : SlashStep gloas run.input.result ops.attesterSlashed := by
    refine SlashStep.trans (foldlM_ok_rel (SlashStep gloas) (SlashStep.refl gloas)
      SlashStep.trans (fun _ _ _ ok => ?_) ops.proposerSlashedOk)
      (foldlM_ok_rel (SlashStep gloas) (SlashStep.refl gloas) SlashStep.trans
        (fun _ _ _ ok => ?_) ops.attesterSlashedOk)
    · exact ⟨effectiveKept_proposerSlashing ok, (sameSizes_processProposerSlashing ok).1,
        paymentWrites_slashValidator (slashValidator_of_processProposerSlashing ok),
        frame_processProposerSlashing ok⟩
    · exact ⟨effectiveKept_attesterSlashing ok, (sameSizes_processAttesterSlashing ok).1,
        foldlM_slashIfSlashable_rel (fun a b => PaymentWrites a b gloas)
          (fun state => PaymentWrites.refl state gloas) PaymentWrites.trans
          (fun _ _ slashedOk => paymentWrites_slashValidator slashedOk)
          (foldlM_slashIfSlashable_of_processAttesterSlashing ok),
        frame_processAttesterSlashing ok⟩
  have sizeEq : ops.attesterSlashed.validators.data.size = pre.validators.data.size :=
    slashed.2.1.trans started.validators_size_eq
  have frame : BlockFrame pre ops.attesterSlashed :=
    (frame_operationsInput started).trans slashed.2.2.2
  have firstBalances := balances_of_kept
    (EffectiveKept.trans input.1 slashed.1 input.2.1) sizeEq balances
  have firstLe : weightAt ops.attesterSlashed gloas slot ≤ bound + Models.stake weight voters :=
    Nat.le_trans (weightAt_le_of_writes (input.2.2.trans slashed.2.2.1) slot) le
  -- The attestations start where they read the attesters of the state before the block.
  have indices : ∀ attestation ∈ block.body.attestations.data,
      getAttestingIndices config ops.attesterSlashed attestation =
        getAttestingIndices config pre attestation :=
    fun attestation member => getAttestingIndices_attestationsStart apart started
      ops.proposerSlashedOk ops.attesterSlashedOk ops.attestedOk (Array.mem_toList_iff.mpr member)
  obtain ⟨voted, votedFrom, votedLe, votedMarked⟩ :=
    attestations_weight (gloas := gloas) indices sizeEq firstBalances
      block.body.attestations.data.toList (fun _ member => Array.mem_toList_iff.mp member) rfl rfl
      frame.slot frame.blockRoots ops.attestedOk firstLe
      (fun v member => (marked v member).of_blockFrame frame) subset_rfl
  -- After the attestations, the block keeps the builder fields and is a block frame.
  have exitsBuilder := BuilderFrame.foldlM
    (fun _ _ _ ok => builderFrame_initiateValidatorExit (processVoluntaryExit_initiates ok))
    ops.exitedOk
  have changesBuilder := BuilderFrame.foldlM (fun _ _ _ ok => by
      obtain ⟨changeRun, rfl⟩ := processBlsToExecutionChange_ok ok
      exact builderFrame_setValidator changeRun.nextOk) ops.changedOk
  have syncBuilder := run.syncedStep_of BuilderFrame BuilderFrame.refl
    (fun _ ok => builderFrame_processSyncAggregate ok)
  have exitsFrame := foldlM_ok_rel BlockFrame BlockFrame.refl BlockFrame.trans
    (fun _ _ _ ok => frame_processVoluntaryExit ok) ops.exitedOk
  have changesFrame := foldlM_ok_rel BlockFrame BlockFrame.refl BlockFrame.trans
    (fun _ _ _ ok => frame_processBlsToExecutionChange ok) ops.changedOk
  have operated : run.operated = ops.changed := opsEq.trans ops.result_eq_changed
  rw [operated] at syncBuilder
  have tailFrame := exitsFrame.trans (changesFrame.trans (operated ▸ run.frame_syncAggregate))
  refine ⟨voted, votedFrom, ?_, fun v member => (votedMarked v member).of_blockFrame tailFrame⟩
  rw [weightAt_of_frame (exitsBuilder.trans (changesBuilder.trans syncBuilder))]
  exact votedLe

/-! ## A slot -/

/-- From Fulu, an epoch step that succeeds fits two epochs of slots in 64 bits.

It draws the proposers of a later epoch, whose last slot is past a whole epoch. -/
private theorem slotsPerEpoch_le_of_processEpoch {fork : Fork} (fulu : .fusaka ≤ fork)
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) :
    2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by
  obtain ⟨before, next, -, step, -⟩ := processEpoch_cut .proposerLookahead computed
  rw [EpochStage.action_cases] at step
  simp only [EpochStage.Edge, fulu, ↓reduceDIte] at step
  obtain ⟨epoch, last, epochNat, drawn, -⟩ := processProposerLookahead_spec step
  unfold getBeaconProposerIndices at drawn
  simp only [bind_ok_iff] at drawn
  obtain ⟨_, -, _, -, proposersOk⟩ := drawn
  obtain ⟨start, startOk, each⟩ := computeProposerIndices_eq_ok_iff.mp proposersOk
  have positive := preset.slotsPerEpoch_toNat_pos
  have lastSlot := (each (preset.SLOTS_PER_EPOCH.toNat - 1) (by omega)).1
  unfold computeStartSlotAtEpoch at startOk
  have startNat := (Uint64.mulChecked_ok_iff.mp startOk).2
  have past := Nat.le_mul_of_pos_left preset.SLOTS_PER_EPOCH.toNat
    (show 0 < epoch.toNat by omega)
  omega

/-- From Gloas, one slot keeps the weight of the payment of a slot and its marked voters.

Else that weight is zero: at a new epoch it leaves the window, or comes in empty. -/
private theorem slot_weight {fork : Fork} (gloas : .glamsterdam ≤ fork)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) (slot : Slot) :
    weightAt after gloas slot = 0 ∨ (weightAt after gloas slot = weightAt state gloas slot ∧
      ∀ v, Marked state slot v → Marked after slot v) := by
  have grows := advanceSlot_registryGrows computed
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := builderFrame_processSlot run.cachedOk
  obtain ⟨cachedPrevious, cachedCurrent⟩ := processSlot_participation run.cachedOk
  have cachedValidators : run.cached.validators = state.validators := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
  have nextNat := run.next_toNat
  have positive := preset.slotsPerEpoch_toNat_pos
  have nextOffset : (run.next % preset.SLOTS_PER_EPOCH).toNat =
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mod, nextNat]
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨boundary, epochedOk⟩ | ⟨inside, same⟩
  swap
  · -- Inside an epoch, the slot keeps the epoch, the payments and the flags.
    have notLast : ¬preset.SLOTS_PER_EPOCH.toNat ∣ state.slot.toNat + 1 := by
      intro divides
      apply inside
      apply UInt64.toNat_inj.mp
      rw [nextOffset, Nat.mod_eq_zero_of_dvd divides]
      rfl
    have epoch : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      change run.next.toNat / _ = _
      rw [nextNat, Nat.succ_div]
      simp [notLast]
    have located : slotPaymentPosition run.result slot = slotPaymentPosition state slot :=
      slotPaymentPosition_congr_epoch
        (by simpa only [getCurrentEpoch_toNat] using congrArg UInt64.toNat epoch) slot
    refine .inr ⟨?_, fun v held altair current sideAt => ?_⟩
    · simp only [weightAt, located, paymentAt, same, cachedFrame.payments]
    · rw [paymentSide_congr epoch] at sideAt
      obtain ⟨flagged, inside⟩ := held altair current sideAt
      have read : recentParticipation run.result altair current =
          recentParticipation state altair current := by
        change recentParticipation run.epoched altair current = _
        rw [same]
        cases current
        · exact congrFun cachedPrevious altair
        · exact congrFun cachedCurrent altair
      refine ⟨by rw [read]; exact flagged, ?_⟩
      change v.toNat < run.epoched.validators.data.size
      rw [same, cachedValidators]
      exact inside
  -- At a new epoch, the payments move down a half and the flags of the epoch become previous.
  have divides : preset.SLOTS_PER_EPOCH.toNat ∣ state.slot.toNat + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← nextOffset, boundary]
    rfl
  have bound := slotsPerEpoch_le_of_processEpoch (Nat.le_trans (by decide) gloas) epochedOk
  have epochNext : (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    change run.next.toNat / _ = _
    rw [nextNat, Nat.succ_div]
    simp [divides]
  have previousNext := getPreviousEpoch_toNat run.result
  obtain ⟨pending, paid, -, pendingFrame, paidOk, paidFrame⟩ :=
    processEpoch_builderSplit (gloas := gloas) epochedOk
  obtain ⟨-, -, -, shifted⟩ := processBuilderPendingPayments_spec paidOk
  have read : ∀ k, paymentAt run.result gloas k = paymentAt paid gloas k := fun k =>
    paidFrame.paymentAt gloas k
  have pendingRead : ∀ k, paymentAt pending gloas k = paymentAt state gloas k := fun k =>
    (pendingFrame.paymentAt gloas k).trans (cachedFrame.paymentAt gloas k)
  have offset := Nat.mod_lt slot.toNat positive
  -- With two epochs of slots in 64 bits, a position of the second half does not wrap.
  have second : (preset.SLOTS_PER_EPOCH + slot % preset.SLOTS_PER_EPOCH).toNat =
      preset.SLOTS_PER_EPOCH.toNat + slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases current : computeEpochAtSlot preset slot = getCurrentEpoch run.result
  · -- A slot of the new epoch has the empty payment of the second half.
    left
    have located : slotPaymentPosition run.result slot =
        some (preset.SLOTS_PER_EPOCH + slot % preset.SLOTS_PER_EPOCH) := by
      unfold slotPaymentPosition
      simp [current]
    simp only [weightAt, located, second, read,
      paymentAt_shiftPayments_late shifted (Nat.le_add_right _ _)]
    rfl
  by_cases previous : computeEpochAtSlot preset slot = getPreviousEpoch run.result
  swap
  · -- A slot of an older epoch has left the window.
    left
    have located : slotPaymentPosition run.result slot = none := by
      unfold slotPaymentPosition
      simp [current, previous]
    simp only [weightAt, located]
  -- A slot of the ending epoch keeps its payment, now in the first half.
  right
  have ending : computeEpochAtSlot preset slot = getCurrentEpoch state := by
    apply UInt64.toNat_inj.mp
    rw [previous, previousNext, epochNext]
    rfl
  have distinct : getPreviousEpoch run.result ≠ getCurrentEpoch run.result := fun same => by
    have := congrArg UInt64.toNat same
    omega
  have located : slotPaymentPosition run.result slot = some (slot % preset.SLOTS_PER_EPOCH) := by
    unfold slotPaymentPosition
    simp [previous, distinct]
  have locatedBefore : slotPaymentPosition state slot =
      some (preset.SLOTS_PER_EPOCH + slot % preset.SLOTS_PER_EPOCH) := by
    unfold slotPaymentPosition
    simp [ending]
  refine ⟨?_, fun v held altair epoch sideAt => ?_⟩
  · simp only [weightAt, located, locatedBefore, second, read, UInt64.toNat_mod,
      paymentAt_shiftPayments_early shifted offset, pendingRead, Nat.add_comm]
  have sideAfter : paymentSide run.result slot = some false := by
    unfold paymentSide
    simp [previous, distinct]
  have sideBefore : paymentSide state slot = some true := by
    unfold paymentSide
    simp [ending]
  rw [sideAfter, Option.some.injEq] at sideAt
  subst sideAt
  obtain ⟨flagged, inside⟩ := held altair true sideBefore
  refine ⟨fun zero => ?_, Nat.lt_of_lt_of_le inside grows⟩
  have epochedAltair := epochedOk
  rw [processEpoch_of_altair altair] at epochedAltair
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ := processEpochAltair_split epochedAltair
  obtain ⟨-, -, -, -, -, justifiedValidators, -, -, -, justifiedCurrent⟩ :=
    processJustificationAndFinalization_keeps justifiedOk
  have headGrows := head.registryGrows
  rw [justifiedValidators, cachedValidators] at headGrows
  -- The rotation makes the flags of the ending epoch previous, and keeps the old positions.
  rcases (tail.flags altair v.toNat 0).1 zero with rotated | ⟨-, late⟩
  · rcases (head.flags altair v.toNat 0).2 rotated with old | ⟨-, late⟩
    · rw [justifiedCurrent, cachedCurrent] at old
      exact flagged old
    · rw [justifiedValidators, cachedValidators] at late
      omega
  · change rooted.validators.data.size ≤ v.toNat at late
    omega

/-- From Gloas, a state has no weight at a slot, or its weight is bounded and its voters marked. -/
private def WeightKept {fork : Fork} (slot : Slot) (weight : ValidatorIndex → Nat) (bound : Nat)
    (voters : Finset ValidatorIndex) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) : Prop :=
  weightAt state gloas slot = 0 ∨
    (weightAt state gloas slot ≤ bound + Models.stake weight voters ∧
      ∀ v ∈ voters, Marked state slot v)

/-- The upgrade to PQ keeps each pending payment, or empties it. -/
private theorem paymentAt_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (position : Nat) :
    paymentAt post (by decide) position = paymentAt pre (by decide) position ∨
      paymentAt post (by decide) position = .empty := by
  by_cases inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat
  · rw [paymentAt_of_lt inside, paymentAt_of_lt inside]
    rcases upgradeToPq_builderPendingPayments upgraded position inside with
      ⟨-, kept⟩ | ⟨-, builder, -, cleared⟩
    · exact .inl kept
    · split at cleared
      · exact .inl cleared
      · exact .inr cleared
  · left
    simp [paymentAt, Nat.not_lt.mp inside]

/-- The upgrade to PQ keeps the bounded weight of a slot and the marks of its voters. -/
private theorem WeightKept.upgradeToPq {slot : Slot} {weight : ValidatorIndex → Nat} {bound : Nat}
    {voters : Finset ValidatorIndex} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (held : WeightKept slot weight bound voters pre (by decide)) :
    WeightKept slot weight bound voters post (by decide) := by
  have size := upgradeToPq_validators_size upgraded
  have lower : weightAt post (by decide) slot ≤ weightAt pre (by decide) slot := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, same⟩ := upgradeToPq_ok_iff.mp upgraded
    unfold weightAt
    have position : slotPaymentPosition post slot = slotPaymentPosition pre slot := by
      subst same
      rfl
    rw [position]
    cases slotPaymentPosition pre slot with
    | none => exact Nat.le_refl _
    | some place =>
      rcases paymentAt_upgradeToPq upgraded place.toNat with kept | cleared
      · exact Nat.le_of_eq (congrArg (·.weight.toNat) kept)
      · exact (congrArg (·.weight.toNat) cleared).le.trans (Nat.zero_le _)
  rcases held with zero | ⟨below, marks⟩
  · exact .inl (Nat.le_zero.mp (zero ▸ lower))
  · refine .inr ⟨Nat.le_trans lower below, fun v member altair current side => ?_⟩
    obtain ⟨_, _, _, _, _, -, -, -, -, -, same⟩ := upgradeToPq_ok_iff.mp upgraded
    have kept := marks v member (by decide) current (by subst same; exact side)
    rw [size]
    subst same
    cases current <;> exact kept

/-- An upgrade keeps the bounded weight of a slot and the marks of its voters. -/
private theorem upgradeNext_weight {slot : Slot} {weight : ValidatorIndex → Nat} {bound : Nat}
    {voters : Finset ValidatorIndex} {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The weight is kept at `pre` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ pre.fork,
      WeightKept slot weight bound voters pre.state gloas)
    -- The next upgrade takes `pre` to `post`.
    (computed : upgradeNext config checks pre = .ok post) :
    -- The weight is then kept at `post` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ post.val.fork,
      WeightKept slot weight bound voters post.val.state gloas := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- Only the upgrades to Gloas, to Heze and to PQ reach a fork that has builders.
  all_goals first
    | (subst computed; intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | (intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
        | (intro _
           refine Or.inl ?_
           unfold weightAt
           split
           · rw [paymentAt_of_replicate (upgradeToGloas_builderFields upgraded).1]
             rfl
           · rfl)
        | (intro _
           obtain rfl := upgradeToHeze_ok_iff.mp upgraded
           -- The upgrade to Heze copies the payments, the flags and the registry.
           have same : weightAt (upgradeHezeFields config state) (by decide) slot =
               weightAt state (by decide) slot := rfl
           refine (holds (Nat.le_refl _)).imp (fun zero => same.trans zero)
             (And.imp (fun below => same ▸ below) fun marks v member _ current side => ?_)
           have kept := marks v member (show Fork.altair ≤ Fork.glamsterdam by decide) current side
           cases current <;> exact kept)
        | (intro _
           exact WeightKept.upgradeToPq upgraded
             (holds (show Fork.glamsterdam ≤ Fork.hegota by decide))))

/-- One step adds weight to a slot only by its same-slot voters, and keeps the others marked. -/
private theorem step_weight
    -- The ring of RANDAO mixes spans more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A step of a run takes `u` to `w`.
    {u w : ForkedBeaconState preset} (step : Step config checks u w) {slot : Slot}
    {weight : ValidatorIndex → Nat} {bound : Nat} {voters : Finset ValidatorIndex}
    -- Each validator outside the voters has an effective balance at most its weight.
    (balances : ∀ (i : ValidatorIndex) (validator : Validator), i ∉ voters →
      u.state.validators.data[i.toNat]? = some validator →
        validator.effectiveBalance.toNat ≤ weight i)
    -- The payment of the slot weighs at most `bound` plus the weight of the voters.
    (le : u.slotPaymentWeight slot ≤ bound + Models.stake weight voters)
    -- From Gloas, each voter has a nonzero byte of flags in the epoch of the slot.
    (marked : ∀ _ : .glamsterdam ≤ u.fork, ∀ v ∈ voters, Marked u.state slot v) :
    -- The voters change to a set `voters'`.
    ∃ voters' : Finset ValidatorIndex,
      -- Each voter is an old voter, or casts a vote of the step.
      (∀ i ∈ voters', i ∈ voters ∨ ∃ data, (i, data) ∈ step.votes ∧
        -- The vote is at the slot.
        data.slot = slot ∧
        -- The vote is for the block of its own slot.
        isAttestationSameSlot u.state data = .ok true ∧
        -- The new voter is inside the registry.
        i.toNat < u.state.validators.data.size) ∧
      -- The payment of the slot weighs at most `bound` plus the weight of `voters'`.
      w.slotPaymentWeight slot ≤ bound + Models.stake weight voters' ∧
      -- From Gloas, each voter is marked in the epoch of the slot.
      ∀ _ : .glamsterdam ≤ w.fork, ∀ v ∈ voters', Marked w.state slot v := by
  -- A state with no weight at the slot needs no voter.
  have empty : ¬.glamsterdam ≤ w.fork ∨ (∃ gloas, weightAt w.state gloas slot = 0) →
      ∃ voters' : Finset ValidatorIndex,
        (∀ i ∈ voters', i ∈ voters ∨ ∃ data, (i, data) ∈ step.votes ∧ data.slot = slot ∧
          isAttestationSameSlot u.state data = .ok true ∧
          i.toNat < u.state.validators.data.size) ∧
        w.slotPaymentWeight slot ≤ bound + Models.stake weight voters' ∧
        ∀ _ : .glamsterdam ≤ w.fork, ∀ v ∈ voters', Marked w.state slot v := by
    intro zero
    refine ⟨∅, fun i member => absurd member (Finset.notMem_empty i), ?_,
      fun _ v member => absurd member (Finset.notMem_empty v)⟩
    rcases zero with early | ⟨gloas, zero⟩
    · rw [slotPaymentWeight_of_not w slot early]
      exact Nat.zero_le _
    · rw [slotPaymentWeight_eq w slot gloas, zero]
      exact Nat.zero_le _
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    -- The slot and the upgrades either clear the weight, or keep it and the marks.
    have kept := processUpgrades_induction
      (property := fun forked => ∀ gloas : .glamsterdam ≤ forked.fork,
        WeightKept slot weight bound voters forked.state gloas)
      (fun held stepOk => upgradeNext_weight held stepOk)
      (forked := ⟨u.fork, advanced⟩)
      (fun gloas => by
        rcases slot_weight gloas advancedOk slot with zero | ⟨same, marks⟩
        · exact Or.inl zero
        · refine Or.inr ⟨?_, fun v member => marks v (marked gloas v member)⟩
          rw [same, ← slotPaymentWeight_eq u slot gloas]
          exact le)
      upgraded
    by_cases gloas : .glamsterdam ≤ w.fork
    · rcases kept gloas with zero | ⟨below, marks⟩
      · exact empty (Or.inr ⟨gloas, zero⟩)
      · refine ⟨voters, fun i member => Or.inl member, ?_, fun _ => marks⟩
        rw [slotPaymentWeight_eq w slot gloas]
        exact below
    · exact empty (Or.inl gloas)
  | @block fork _ _ engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    by_cases gloas : .glamsterdam ≤ fork
    · rw [slotPaymentWeight_eq _ slot gloas] at le
      obtain ⟨voters', sources, below, marks⟩ :=
        block_weight apart gloas blockRun.processedOk balances le (marked gloas)
      refine ⟨voters', sources, ?_, fun _ => marks⟩
      rw [slotPaymentWeight_eq _ slot gloas]
      exact below
    · exact empty (Or.inl gloas)

/-- The weight of the payment of a slot grows along a run only by same-slot voters. -/
theorem Run.slotPaymentWeight_le {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`, and `slot` is the slot of the payment.
    (run : Run config checks x y) (slot : Slot)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart :
      -- A block's RANDAO step thus never writes a mix that the seeds of its votes read.
      preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- There are a set `voters` and a balance `balance` for each of them.
    ∃ (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat),
      -- Each voter has a step from `u` to `w`.
      (∀ i ∈ voters, ∃ u w, ∃ step : Step config checks u w,
        -- The run contains that step; it may be any block with the vote, not one that added weight.
        run.Contains step ∧
        -- The block carries a vote `data` of the voter, at the slot.
        ∃ data validator, (i, data) ∈ step.votes ∧ data.slot = slot ∧
          -- The vote is same-slot; at slot 0 every vote is, as the specification defines.
          isAttestationSameSlot u.state data = .ok true ∧
          -- Before the block, the registry holds the voter as `validator`.
          u.state.validators.data[i.toNat]? = some validator ∧
          -- The balance of the voter is its effective balance before the block.
          balance i = validator.effectiveBalance.toNat) ∧
      -- The weight grows by at most the balances of the voters, each counted once.
      y.slotPaymentWeight slot ≤ x.slotPaymentWeight slot + Models.stake balance voters := by
  -- Along the run, the voters also keep marks of their votes in the state reached.
  suffices along : ∃ (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat),
      (∀ i ∈ voters, ∃ u w, ∃ step : Step config checks u w, run.Contains step ∧
        ∃ data validator, (i, data) ∈ step.votes ∧ data.slot = slot ∧
          isAttestationSameSlot u.state data = .ok true ∧
          u.state.validators.data[i.toNat]? = some validator ∧
          balance i = validator.effectiveBalance.toNat) ∧
      y.slotPaymentWeight slot ≤ x.slotPaymentWeight slot + Models.stake balance voters ∧
      ∀ _ : .glamsterdam ≤ y.fork, ∀ v ∈ voters, Marked y.state slot v by
    obtain ⟨voters, balance, sources, below, -⟩ := along
    exact ⟨voters, balance, sources, below⟩
  induction run with
  | nil =>
    exact ⟨∅, fun _ => 0, fun i member => absurd member (Finset.notMem_empty i), by simp,
      fun _ v member => absurd member (Finset.notMem_empty v)⟩
  | @snoc u w pre step ih =>
    obtain ⟨voters, balance, sources, below, marked⟩ := ih
    -- A voter keeps its balance; any other validator weighs its effective balance now.
    let weight : ValidatorIndex → Nat := fun i =>
      if i ∈ voters then balance i
      else ((u.state.validators.data[i.toNat]?).map (·.effectiveBalance.toNat)).getD 0
    have kept : ∀ i ∈ voters, weight i = balance i := fun i member => ite_eq_left member
    rw [Models.stake_congr fun i member => (kept i member).symm] at below
    obtain ⟨voters', from', below', marks⟩ := step_weight apart step
      (fun i validator outside found => by simp only [weight, outside, found, ite_false]; rfl)
      below marked
    refine ⟨voters', weight, fun i member => ?_, below', marks⟩
    by_cases old : i ∈ voters
    · obtain ⟨before, after, earlier, contains, data, validator, rest⟩ := sources i old
      refine ⟨before, after, earlier, .earlier contains step, data, validator, ?_⟩
      rw [kept i old]
      exact rest
    rcases from' i member with older | ⟨data, vote, slotIs, same, inside⟩
    · exact absurd older old
    refine ⟨_, _, step, .last pre step, data, _, vote, slotIs, same,
      Array.getElem?_eq_getElem inside, ?_⟩
    simp only [weight, old, ite_false, Array.getElem?_eq_getElem inside]
    rfl

end EthLib.Consensus
