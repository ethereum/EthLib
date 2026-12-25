module

public import EthLib.Consensus.Proofs.DirectSafety.Attestations
public import EthLib.Consensus.Proofs.Transition.BuilderDebt
import EthLib.Consensus.Proofs.DirectSafety.Hashes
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

While the payment keeps its amount, it also grows by at least the stake of each new such voter.

[EIP-7732] adds the payments and their weights.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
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

/-- The amount of the payment of the block at a slot, zero outside the window or before Gloas. -/
def ForkedBeaconState.slotPaymentAmount (forked : ForkedBeaconState preset) (slot : Slot) : Nat :=
  if gloas : .glamsterdam ≤ forked.fork then
    match slotPaymentPosition forked.state slot with
    | some position => (paymentAt forked.state gloas position.toNat).withdrawal.amount.toNat
    | none => 0
  else 0

/-- From Altair, the participation flags of a validator in the epoch of a slot.

There are none when that epoch is neither the current nor the previous one.

There are none for an index past the registry. -/
def ForkedBeaconState.slotEpochFlags (forked : ForkedBeaconState preset) (slot : Slot)
    (validator : ValidatorIndex) : Option ParticipationFlags :=
  if altair : .altair ≤ forked.fork then
    if validator.toNat < forked.state.validators.data.size then
      -- The current epoch comes first, as for the position of the payment.
      if computeEpochAtSlot preset slot = getCurrentEpoch forked.state then
        (forked.state.currentEpochParticipation altair).data[validator.toNat]?
      else if computeEpochAtSlot preset slot = getPreviousEpoch forked.state then
        (forked.state.previousEpochParticipation altair).data[validator.toNat]?
      else none
    else none
  else none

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
  have epoch : getCurrentEpoch after = getCurrentEpoch state := frame.epochs.1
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

/-! ## The lower bound: payments and voters -/

/-- From Gloas, the payment of the block at a slot, or the payment of no bid outside the window. -/
private def slotPayment {fork : Fork} (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (slot : Slot) : BuilderPendingPayment :=
  match slotPaymentPosition state slot with
  | some position => paymentAt state gloas position.toNat
  | none => .empty

private theorem weightAt_eq_slotPayment {fork : Fork} (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (slot : Slot) :
    weightAt state gloas slot = (slotPayment state gloas slot).weight.toNat := by
  unfold weightAt slotPayment
  split <;> rfl

private theorem slotPaymentAmount_eq (forked : ForkedBeaconState preset) (slot : Slot)
    (gloas : .glamsterdam ≤ forked.fork) :
    forked.slotPaymentAmount slot =
      (slotPayment forked.state gloas slot).withdrawal.amount.toNat := by
  simp only [ForkedBeaconState.slotPaymentAmount, gloas, ↓reduceDIte, slotPayment]
  split <;> rfl

/-- A validator with a nonzero byte of flags in the epoch of a slot. -/
private def Voted {fork : Fork} (state : BeaconState preset fork) (slot : Slot)
    (v : ValidatorIndex) : Prop :=
  ∃ (altair : .altair ≤ fork) (current : Bool) (flags : ParticipationFlags),
    paymentSide state slot = some current ∧
      (recentParticipation state altair current).data[v.toNat]? = some flags ∧ flags ≠ 0

/-- A validator that votes after a block frame already voted before it. -/
private theorem Voted.of_blockFrame {fork : Fork} {state after : BeaconState preset fork}
    (frame : BlockFrame state after) {slot : Slot} {v : ValidatorIndex}
    (voted : Voted after slot v) : Voted state slot v := by
  obtain ⟨altair, current, flags, side, found, nonzero⟩ := voted
  have epoch : getCurrentEpoch after = getCurrentEpoch state := frame.epochs.1
  rw [paymentSide_congr epoch] at side
  refine ⟨altair, current, flags, side, ?_, nonzero⟩
  have kept := frame.flags altair v.toNat flags
  cases current
  · rcases kept.1 found with old | ⟨zero, -⟩
    · exact old
    · exact absurd zero nonzero
  · rcases kept.2 found with old | ⟨zero, -⟩
    · exact old
    · exact absurd zero nonzero

/-- The voters with no vote in the epoch of a slot at a first state, and one at a second. -/
private noncomputable def freshVoters (voters : Finset ValidatorIndex) (slot : Slot)
    (first second : ForkedBeaconState preset) : Finset ValidatorIndex := by
  classical
  exact voters.filter fun i => ¬Voted first.state slot i ∧ Voted second.state slot i

private theorem mem_freshVoters {voters : Finset ValidatorIndex} {slot : Slot}
    {first second : ForkedBeaconState preset} {i : ValidatorIndex} :
    i ∈ freshVoters voters slot first second ↔
      i ∈ voters ∧ ¬Voted first.state slot i ∧ Voted second.state slot i := by
  classical
  unfold freshVoters
  exact Finset.mem_filter

/-- No voter is fresh from a state to itself. -/
private theorem stake_freshVoters_self (balance : ValidatorIndex → Nat)
    (voters : Finset ValidatorIndex) (slot : Slot) (state : ForkedBeaconState preset) :
    Models.stake balance (freshVoters voters slot state state) = 0 := by
  have none : freshVoters voters slot state state = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i member => by
      obtain ⟨-, no, yes⟩ := mem_freshVoters.mp member
      exact no yes
  simp [none, Models.stake]

/-- The fresh voters over two stretches weigh at most the fresh voters of each stretch. -/
private theorem stake_freshVoters_trans (balance : ValidatorIndex → Nat)
    (voters : Finset ValidatorIndex) (slot : Slot) (a b c : ForkedBeaconState preset) :
    Models.stake balance (freshVoters voters slot a c) ≤
      Models.stake balance (freshVoters voters slot a b) +
        Models.stake balance (freshVoters voters slot b c) := by
  have disjoint : Disjoint (freshVoters voters slot a b) (freshVoters voters slot b c) := by
    rw [Finset.disjoint_left]
    intro i one two
    exact (mem_freshVoters.mp two).2.1 (mem_freshVoters.mp one).2.2
  unfold Models.stake
  rw [← Finset.sum_union disjoint]
  apply Finset.sum_le_sum_of_subset
  intro i member
  obtain ⟨inside, before, after⟩ := mem_freshVoters.mp member
  by_cases middle : Voted b.state slot i
  · exact Finset.mem_union_left _ (mem_freshVoters.mpr ⟨inside, before, middle⟩)
  · exact Finset.mem_union_right _ (mem_freshVoters.mpr ⟨inside, middle, after⟩)

/-- From one state to another, the payment of a slot empties, or keeps its amount.

When it keeps it, its weight grows by at least the balances of the fresh voters. -/
private def Gains (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat) (slot : Slot)
    (first second : ForkedBeaconState preset) : Prop :=
  second.slotPaymentAmount slot = 0 ∨
    (second.slotPaymentAmount slot = first.slotPaymentAmount slot ∧
      first.slotPaymentWeight slot + Models.stake balance (freshVoters voters slot first second) ≤
        second.slotPaymentWeight slot)

private theorem Gains.trans {voters : Finset ValidatorIndex} {balance : ValidatorIndex → Nat}
    {slot : Slot} {a b c : ForkedBeaconState preset} (one : Gains voters balance slot a b)
    (two : Gains voters balance slot b c) : Gains voters balance slot a c := by
  rcases two with zero | ⟨amount, weight⟩
  · exact .inl zero
  rcases one with zero | ⟨amount', weight'⟩
  · exact .inl (amount.trans zero)
  · have split := stake_freshVoters_trans balance voters slot a b c
    exact .inr ⟨amount.trans amount', by omega⟩

/-- The epoch of a slot on the side of the window of an epoch is that epoch. -/
private theorem epoch_eq_of_paymentSide {fork : Fork} {state : BeaconState preset fork}
    {slot : Slot} {epoch : Epoch}
    -- The epoch is the previous or the current one.
    (recent : epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state)
    -- The slot is on the side of that epoch.
    (side : paymentSide state slot = some (epoch == getCurrentEpoch state)) :
    computeEpochAtSlot preset slot = epoch := by
  unfold paymentSide at side
  by_cases here : computeEpochAtSlot preset slot = getCurrentEpoch state
  · rw [ite_eq_left here] at side
    have now : epoch = getCurrentEpoch state := by simpa using side.symm
    rw [here, now]
  · rw [ite_eq_right here] at side
    by_cases previous : computeEpochAtSlot preset slot = getPreviousEpoch state
    · rw [ite_eq_left previous] at side
      have notNow : epoch ≠ getCurrentEpoch state := by simpa using side.symm
      rw [previous, recent.resolve_right notNow]
    · rw [ite_eq_right previous] at side
      cases side

/-! ## The lower bound: one attestation -/

/-- From Gloas, an attestation keeps the withdrawal of the payment of a slot.

With a positive amount, the payment gains at least the balances of the voters that it makes vote.
-/
private theorem attestation_gains {fork : Fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {mid next : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    -- The attestation takes `mid` to `next`.
    (computed : processAttestation config checks mid parentSlot attestation = .ok next)
    {slot : Slot} {voters : Finset ValidatorIndex} {balance : ValidatorIndex → Nat}
    -- Each voter has an effective balance at least its balance.
    (balances : ∀ i ∈ voters, ∀ validator : Validator,
      mid.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- An attestation of a voter for a slot of the epoch of `slot` is at `slot`.
    (votes : ∀ i ∈ voters, ∀ attesters, getAttestingIndices config mid attestation = .ok attesters →
      i ∈ attesters →
        computeEpochAtSlot preset attestation.data.slot = computeEpochAtSlot preset slot →
        -- It is also for the block of its own slot.
        attestation.data.slot = slot ∧ isAttestationSameSlot mid attestation.data = .ok true) :
    -- The withdrawal of the payment stays.
    (slotPayment next gloas slot).withdrawal = (slotPayment mid gloas slot).withdrawal ∧
      -- With a positive amount, the weight grows by at least the balances of the fresh voters.
      (0 < (slotPayment mid gloas slot).withdrawal.amount.toNat →
        (slotPayment mid gloas slot).weight.toNat +
            Models.stake balance (freshVoters voters slot ⟨fork, mid⟩ ⟨fork, next⟩) ≤
          (slotPayment next gloas slot).weight.toNat) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have final : _ = Except.ok run.result := run.weighedOk gloas
  have folded := run.foldedOk
  have raisedOk := run.raisedOk
  have recent := run.recentOk
  have slotEpoch := run.slotEpochOk
  obtain ⟨position, -⟩ := slotPaymentPosition_of_attestation recent slotEpoch
  -- A slot on the side of the target has the epoch of the attestation.
  have epochOf :
      paymentSide mid slot = some (attestation.data.target.epoch == getCurrentEpoch mid) →
      computeEpochAtSlot preset attestation.data.slot = computeEpochAtSlot preset slot :=
    fun sideSlot => slotEpoch.symm.trans (epoch_eq_of_paymentSide recent sideSlot).symm
  generalize (attestation.data.target.epoch == getCurrentEpoch mid) = current
    at final folded raisedOk position epochOf
  obtain ⟨sizeEq, -⟩ := foldlM_addAttesterFlags_zero folded
  have nodup := getAttestingIndices_nodup run.attestersOk
  obtain ⟨others, -⟩ := foldlM_addAttesterFlags nodup folded
  obtain ⟨raisedInside, -, raisedEq⟩ := increaseBalance_eq_ok_iff.mp raisedOk
  have shaped := recordPaymentWeight_eq final
  -- The weighing keeps the registry and the slot, and writes one list of flags.
  have raisedValidators : run.raised.validators = mid.validators := by
    rw [raisedEq]
    cases current <;> rfl
  have raisedPayments : run.raised.builderPendingPayments = mid.builderPendingPayments := by
    rw [raisedEq]
    cases current <;> rfl
  have raisedSlot : run.raised.slot = mid.slot := by
    rw [raisedEq]
    cases current <;> rfl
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
  -- An attester is in the registry.
  have registered : ∀ v ∈ run.attesters, v.toNat < mid.validators.data.size := fun v member =>
    lt_size_of_getAttestingIndices run.attestersOk v member
  -- A fresh voter is a new attester of a same-slot vote at the slot, on the side of the slot.
  have fresh : ∀ v ∈ freshVoters voters slot ⟨fork, mid⟩ ⟨fork, run.result⟩,
      v ∈ run.attesters ∧ attestation.data.slot = slot ∧
        isAttestationSameSlot mid attestation.data = .ok true ∧
        (recentParticipation mid altair current).data[v.toNat]? = some 0 ∧
        run.updated.data[v.toNat]? ≠ some 0 := by
    intro v member
    obtain ⟨inside, before, after⟩ := mem_freshVoters.mp member
    obtain ⟨altair', side, value, sideAt, found, nonzero⟩ := after
    change paymentSide run.result slot = some side at sideAt
    rw [sideNext] at sideAt
    change (recentParticipation run.result altair side).data[v.toNat]? = some value at found
    rw [flags] at found
    split at found
    swap
    · exact absurd ⟨altair, side, value, sideAt, found, nonzero⟩ before
    rename_i onSide
    rw [onSide] at sideAt
    have size : v.toNat < (recentParticipation mid altair current).data.size := by
      have := (Array.getElem?_eq_some_iff.mp found).1
      rw [sizeEq] at this
      unfold recentParticipation
      exact this
    have zero : (recentParticipation mid altair current).data[v.toNat]? = some 0 := by
      rw [Array.getElem?_eq_getElem size]
      refine congrArg some (Classical.byContradiction fun nonzero' => before ?_)
      exact ⟨altair, current, _, sideAt, Array.getElem?_eq_getElem size, nonzero'⟩
    have attests : v ∈ run.attesters := Classical.byContradiction fun outside => by
      have kept := others v.toNat fun attester member same =>
        outside (UInt64.toNat_inj.mp same ▸ member)
      have both : some value = some 0 := found.symm.trans (kept.trans zero)
      exact nonzero (Option.some.inj both)
    obtain ⟨slotIs, sameSlot⟩ :=
      votes v inside run.attesters run.attestersOk attests (epochOf sideAt)
    exact ⟨attests, slotIs, sameSlot, zero, fun same => nonzero (Option.some.inj
      (found.symm.trans same))⟩
  cases located : slotPaymentPosition mid slot with
  | none =>
    have emptyMid : slotPayment mid gloas slot = .empty := by
      simp only [slotPayment, located]
    have emptyNext : slotPayment run.result gloas slot = .empty := by
      simp only [slotPayment, positionNext, located]
    rw [emptyMid, emptyNext]
    exact ⟨rfl, fun positive => absurd positive (by decide)⟩
  | some here =>
  have payMid : slotPayment mid gloas slot = paymentAt mid gloas here.toNat := by
    simp only [slotPayment, located]
  have payNext : slotPayment run.result gloas slot = paymentAt run.result gloas here.toNat := by
    simp only [slotPayment, positionNext, located]
  rw [payMid, payNext]
  by_cases target : here.toNat = attestationPaymentPosition preset current attestation.data.slot
  swap
  · -- Another payment is weighed, so no voter is fresh and this payment stays.
    have same : paymentAt run.result gloas here.toNat = paymentAt mid gloas here.toNat := by
      rw [paymentAt_recordPaymentWeight_other final target]
      simp only [paymentAt, raisedPayments]
    have none : freshVoters voters slot ⟨fork, mid⟩ ⟨fork, run.result⟩ = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v member => target (by
        obtain ⟨-, slotIs, -⟩ := fresh v member
        rw [slotIs, located] at position
        rw [Option.some.inj position, attestationPaymentPosition, slotIs])
    refine ⟨by rw [same], fun _ => ?_⟩
    rw [none, same]
    simp [Models.stake]
  -- The weighed payment is that of the slot.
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
  have before : paymentAt mid gloas here.toNat =
      (run.raised.builderPendingPayments gloas).elements[
        attestationPaymentPosition preset current attestation.data.slot] := by
    simp only [paymentAt, target, ← raisedPayments, Vector.getElem?_eq_getElem inside,
      Option.getD_some]
  have after : paymentAt run.result gloas here.toNat =
      { (run.raised.builderPendingPayments gloas).elements[
          attestationPaymentPosition preset current attestation.data.slot] with
        weight := weighed } := by
    rw [Serialization.Ssz.RootedVector.getElem?_eq] at weighedAt
    simp only [paymentAt, target, weighedAt, Option.getD_some]
  rw [before, after]
  refine ⟨rfl, fun positive => ?_⟩
  dsimp only
  rw [weighedEq]
  split
  swap
  · -- With no weighing, no voter is fresh.
    rename_i noWeight
    have none : freshVoters voters slot ⟨fork, mid⟩ ⟨fork, run.result⟩ = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v member => noWeight (by
        obtain ⟨-, -, sameMid, -⟩ := fresh v member
        have raisedSame : isAttestationSameSlot run.raised attestation.data = .ok true := by
          rw [isAttestationSameSlot_congr raisedSlot (by rw [raisedEq]; cases current <;> rfl)]
          exact sameMid
        rw [sameOk, Except.ok.injEq] at raisedSame
        exact ⟨raisedSame, UInt64.lt_iff_toNat_lt.mpr positive⟩)
    rw [none]
    simp [Models.stake]
  -- Each fresh voter is a new attester, which adds its effective balance.
  have nodupList : run.attesters.Nodup := nodup.of_map _
  rw [← List.sum_toFinset _ nodupList]
  refine Nat.add_le_add_left (Nat.le_trans (Finset.sum_le_sum fun v member => ?_)
    (Finset.sum_le_sum_of_subset fun v member =>
      List.mem_toFinset.mpr (fresh v member).1)) _
  obtain ⟨attests, -, -, zero, nonzero⟩ := fresh v member
  have isNew : (if current = true then mid.currentEpochParticipation altair
      else mid.previousEpochParticipation altair).data[v.toNat]? = some 0 ∧
      run.updated.data[v.toNat]? ≠ some 0 := ⟨zero, nonzero⟩
  rw [ite_eq_left isNew, raisedValidators, Array.getElem?_eq_getElem (registered v attests)]
  exact balances v (mem_freshVoters.mp member).1 _ (Array.getElem?_eq_getElem _)

/-! ## The lower bound: the attestations of a block -/

/-- From Gloas, the attestations of a block keep the withdrawal of the payment of a slot.

With a positive amount, the payment gains at least the balances of the voters that they make vote.
-/
private theorem attestations_gains {fork : Fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {pre first : BeaconState preset fork} {block : BeaconBlock preset fork} {parentSlot : Slot}
    {slot : Slot} {voters : Finset ValidatorIndex} {balance : ValidatorIndex → Nat}
    -- The state `first` reads the attesters of each attestation of the block as `pre` does.
    (indices : ∀ attestation ∈ block.body.attestations.data,
      getAttestingIndices config first attestation = getAttestingIndices config pre attestation)
    -- In `first`, each voter has an effective balance at least its balance.
    (balances : ∀ i ∈ voters, ∀ validator : Validator,
      first.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- A vote of a voter in the block, for a slot of the epoch of `slot`, is at `slot`.
    (votes : ∀ i ∈ voters, ∀ data, (i, data) ∈ blockVotes config pre block →
      computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It is also for the block of its own slot, read in `pre`.
        data.slot = slot ∧ isAttestationSameSlot pre data = .ok true) :
    -- Take some attestations of the block.
    ∀ (attestations : List (Attestation preset fork)),
      (∀ attestation ∈ attestations, attestation ∈ block.body.attestations.data) →
      -- Take states `mid` and `last`.
      ∀ {mid last : BeaconState preset fork},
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
        -- The withdrawal of the payment stays.
        (slotPayment last gloas slot).withdrawal = (slotPayment mid gloas slot).withdrawal ∧
          -- With a positive amount, the weight grows by at least the balances of fresh voters.
          (0 < (slotPayment mid gloas slot).withdrawal.amount.toNat →
            (slotPayment mid gloas slot).weight.toNat +
                Models.stake balance (freshVoters voters slot ⟨fork, mid⟩ ⟨fork, last⟩) ≤
              (slotPayment last gloas slot).weight.toNat)
  | [], _, mid, _, _, _, _, _, folded => by
    cases folded
    refine ⟨rfl, fun _ => ?_⟩
    rw [stake_freshVoters_self]
    exact Nat.le_refl _
  | attestation :: rest, inBlock, mid, last, validators, mixes, slotEq, roots, folded => by
    rw [List.foldlM_cons] at folded
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp folded
    have here := List.mem_cons_self (a := attestation) (l := rest)
    obtain ⟨withdrawal, gains⟩ := attestation_gains (gloas := gloas) nextOk
      (fun i member validator found => balances i member validator (by rwa [validators] at found))
      (fun i member attesters attestersOk attests epochs => by
        -- The vote of the attestation is one that the block casts in the state before it.
        have vote : (i, attestation.data) ∈ blockVotes config pre block := by
          refine ⟨attestation, inBlock attestation here, rfl, attesters, ?_, attests⟩
          rw [← indices attestation (inBlock attestation here),
            ← getAttestingIndices_eq_of_eq (congrArg (·.data) validators)
              (congrArg (·.elements) mixes)]
          exact attestersOk
        obtain ⟨slotIs, same⟩ := votes i member attestation.data vote epochs
        refine ⟨slotIs, ?_⟩
        rw [isAttestationSameSlot_congr slotEq roots]
        exact same)
    have registry := processAttestation_registry nextOk
    have inputs := payloadInputs_processAttestation nextOk
    obtain ⟨withdrawal', gains'⟩ := attestations_gains indices balances votes rest
      (fun other member => inBlock other (List.mem_cons_of_mem _ member))
      (registry.1.trans validators) (registry.2.trans mixes) (inputs.slot.trans slotEq)
      (inputs.blockRoots.trans roots) restOk
    refine ⟨withdrawal'.trans withdrawal, fun positive => ?_⟩
    have one := gains positive
    have two := gains' (by rw [withdrawal]; exact positive)
    have split := stake_freshVoters_trans balance voters slot ⟨fork, mid⟩ ⟨fork, next⟩
      ⟨fork, last⟩
    omega

/-! ## The lower bound: a block -/

/-- A step that keeps the slot, and keeps or empties the payment of each slot other than it. -/
private def KeepStep {fork : Fork} (gloas : .glamsterdam ≤ fork) (slot : Slot)
    (state after : BeaconState preset fork) : Prop :=
  after.slot = state.slot ∧ (slot ≠ state.slot →
    slotPayment after gloas slot = slotPayment state gloas slot ∨
      slotPayment after gloas slot = .empty)

private theorem KeepStep.refl {fork : Fork} (gloas : .glamsterdam ≤ fork) (slot : Slot)
    (state : BeaconState preset fork) : KeepStep gloas slot state state :=
  ⟨rfl, fun _ => .inl rfl⟩

private theorem KeepStep.trans {fork : Fork} {gloas : .glamsterdam ≤ fork} {slot : Slot}
    {first second third : BeaconState preset fork} (one : KeepStep gloas slot first second)
    (two : KeepStep gloas slot second third) : KeepStep gloas slot first third := by
  refine ⟨two.1.trans one.1, fun other => ?_⟩
  rcases two.2 (one.1 ▸ other) with same | empty
  · rw [same]
    exact one.2 other
  · exact .inr empty

/-- A step that keeps the slot and keeps or empties each payment is a keeping step. -/
private theorem KeepStep.of_each {fork : Fork} {gloas : .glamsterdam ≤ fork} {slot : Slot}
    {state after : BeaconState preset fork} (slotEq : after.slot = state.slot)
    (each : ∀ position, paymentAt after gloas position = paymentAt state gloas position ∨
      paymentAt after gloas position = .empty) : KeepStep gloas slot state after := by
  refine ⟨slotEq, fun _ => ?_⟩
  unfold slotPayment
  rw [slotPaymentPosition_congr slotEq]
  split
  · exact each _
  · exact .inl rfl

/-- The bid of a block keeps the payment in the window of each other slot. -/
theorem paymentAt_processExecutionPayloadBid_of_ne {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {signed : SignedExecutionPayloadBid preset fork}
    -- The bid takes `state` to `after`.
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after)
    -- The slot is not the slot of the state, which is the slot of the bid.
    {slot : Slot} (other : slot ≠ state.slot) {position : UInt64}
    -- The window holds the payment of that slot at `position`.
    (located : slotPaymentPosition state slot = some position) :
    -- The bid leaves the payment at that position as it was.
    paymentAt after gloas position.toNat = paymentAt state gloas position.toNat := by
  obtain ⟨checked, recorded, recordOk, rfl⟩ := processExecutionPayloadBid_ok computed
  have bidSlot : signed.message.slot = state.slot :=
    (checkExecutionPayloadBid_ok_iff.mp checked).2.2.1
  change paymentAt recorded gloas position.toNat = _
  by_cases paid : 0 < signed.message.value
  · obtain ⟨_, written, -, placed, rfl⟩ := recordBidPayment_of_pos paid recordOk
    rw [paymentAt_set (state := state) rfl, ite_eq_right]
    -- The bid writes the payment of the slot of the state, which is another slot.
    intro same
    apply other
    have atState : slotPaymentPosition state state.slot =
        some (preset.SLOTS_PER_EPOCH + state.slot % preset.SLOTS_PER_EPOCH) := by
      unfold slotPaymentPosition
      simp [getCurrentEpoch]
    refine slot_eq_of_slotPaymentPosition located (atState.trans (congrArg some ?_))
    apply UInt64.toNat_inj.mp
    have small := position.toNat_lt
    have atPosition : position.toNat =
        preset.SLOTS_PER_EPOCH.toNat + (state.slot % preset.SLOTS_PER_EPOCH).toNat := by
      rw [same, placed, bidSlot]
    rw [UInt64.toNat_add]
    omega
  · rw [recordBidPayment_of_value_eq_zero
      (Classical.byContradiction fun nonzero => paid (UInt64.pos_iff_ne_zero.mpr nonzero)),
      Except.ok.injEq] at recordOk
    subst recordOk
    rfl

/-- The bid of a block keeps the payment of each other slot. -/
private theorem keepStep_bid {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {signed : SignedExecutionPayloadBid preset fork}
    (slot : Slot)
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    KeepStep gloas slot state after := by
  have slotEq : after.slot = state.slot := (payloadInputs_processExecutionPayloadBid computed).slot
  refine ⟨slotEq, fun other => .inl ?_⟩
  unfold slotPayment
  rw [slotPaymentPosition_congr slotEq]
  split
  · exact paymentAt_processExecutionPayloadBid_of_ne computed other ‹_›
  · rfl

/-- From Gloas, the steps of a block before its operations keep the payment of each other slot. -/
private theorem keepStepLaws {fork : Fork} (gloas : .glamsterdam ≤ fork) (slot : Slot) :
    BlockInputLaws config checks (KeepStep (preset := preset) gloas slot) where
  refl state := KeepStep.refl gloas slot state
  trans one two := KeepStep.trans one two
  parentPayload ok := KeepStep.of_each (payloadInputs_processParentExecutionPayload ok).slot
    (paymentAt_processParentExecutionPayload ok)
  header ok := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
    exact KeepStep.of_each rfl fun _ => .inl rfl
  execution ok := by
    obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
    -- The withdrawals keep the payments, and the bid writes the payment of its own slot.
    have withdrawnOk := run.withdrawnOk (Nat.le_trans (by decide) gloas)
    have withdrawn : KeepStep gloas slot _ run.withdrawn :=
      KeepStep.of_each (payloadInputs_processWithdrawals withdrawnOk).slot fun position =>
        .inl (by simp only [paymentAt, processWithdrawals_payments gloas withdrawnOk])
    exact withdrawn.trans (keepStep_bid slot (run.bidOk gloas))
  randao ok := by
    obtain ⟨_, rfl⟩ := processRandao_eq ok
    exact KeepStep.of_each rfl fun _ => .inl rfl
  eth1 ok := by
    obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
    rw [← rest]
    exact KeepStep.of_each rfl fun _ => .inl rfl

/-- A slashing keeps or empties each payment. -/
private theorem keepStep_slashValidator {fork : Fork} {gloas : .glamsterdam ≤ fork} {slot : Slot}
    {state after : BeaconState preset fork} {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    KeepStep gloas slot state after :=
  KeepStep.of_each (payloadInputs_slashValidator computed).slot
    (paymentAt_slashValidator computed)

/-- A step that keeps the effective balances and the registry size keeps their lower bound. -/
private theorem balances_ge_of_kept {fork : Fork} {state after : BeaconState preset fork}
    {balance : ValidatorIndex → Nat} {voters : Finset ValidatorIndex}
    -- The effective balances stay.
    (kept : EffectiveKept state after)
    -- The registry size stays.
    (size : after.validators.data.size = state.validators.data.size)
    -- In `state`, each voter has an effective balance at least its balance.
    (balances : ∀ i ∈ voters, ∀ validator : Validator,
      state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat) :
    -- In `after`, each voter has an effective balance at least its balance.
    ∀ i ∈ voters, ∀ validator : Validator, after.validators.data[i.toNat]? = some validator →
      balance i ≤ validator.effectiveBalance.toNat := by
  intro i member validator found
  obtain ⟨inside, -⟩ := Array.getElem?_eq_some_iff.mp found
  have same := kept i.toNat (size ▸ inside)
  obtain ⟨old, oldFound⟩ : ∃ old, state.validators.data[i.toNat]? = some old :=
    ⟨_, Array.getElem?_eq_getElem (size ▸ inside)⟩
  simp only [effectiveAt, found, oldFound, Option.map_some, Option.getD_some] at same
  rw [same]
  exact balances i member old oldFound

/-- A step that keeps the builder fields keeps the payment of each slot. -/
private theorem slotPayment_of_frame {fork : Fork} {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (frame : BuilderFrame state after) (slot : Slot) :
    slotPayment after gloas slot = slotPayment state gloas slot := by
  unfold slotPayment
  rw [slotPaymentPosition_congr frame.slot]
  split
  · rw [frame.paymentAt]
  · rfl

/-- From Gloas, a block at a later slot empties the payment of a slot, or keeps its amount.

When it keeps it, the payment gains at least the balances of the voters that it makes vote. -/
private theorem block_gains
    -- The ring of RANDAO mixes spans more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Gloas or later.
    {fork : Fork} (gloas : .glamsterdam ≤ fork) {engine : ExecutionEngine preset fork}
    {pre post : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `pre` to `post`.
    (computed : processBlock config checks engine pre block = .ok post)
    -- The block is at another slot than `slot`.
    {slot : Slot} (other : slot ≠ pre.slot)
    {voters : Finset ValidatorIndex} {balance : ValidatorIndex → Nat}
    -- Each voter has an effective balance at least its balance.
    (balances : ∀ i ∈ voters, ∀ validator : Validator,
      pre.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- A vote of a voter in the block, for a slot of the epoch of `slot`, is at `slot`.
    (votes : ∀ i ∈ voters, ∀ data, (i, data) ∈ blockVotes config pre block →
      computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It is also for the block of its own slot, read in `pre`.
        data.slot = slot ∧ isAttestationSameSlot pre data = .ok true) :
    -- The payment has no amount after the block.
    (slotPayment post gloas slot).withdrawal.amount.toNat = 0 ∨
      -- Or it keeps its amount.
      ((slotPayment post gloas slot).withdrawal.amount.toNat =
          (slotPayment pre gloas slot).withdrawal.amount.toNat ∧
        -- And its weight grows by at least the balances of the fresh voters.
        (slotPayment pre gloas slot).weight.toNat +
            Models.stake balance (freshVoters voters slot ⟨fork, pre⟩ ⟨fork, post⟩) ≤
          (slotPayment post gloas slot).weight.toNat) := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have started := OperationsInput.of_run run.input
  obtain ⟨ops, opsEq⟩ := processOperations_steps_of_gloas gloas run.operatedOk
  -- Up to the attestations, a block keeps the balances and the payment, and is a block frame.
  have input := (inputStepLaws (config := config) (checks := checks) gloas).walk started
  have inputKeep := (keepStepLaws (config := config) (checks := checks) gloas slot).walk started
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
  have slashKeep : KeepStep gloas slot run.input.result ops.attesterSlashed := by
    refine KeepStep.trans (foldlM_ok_rel (KeepStep gloas slot) (KeepStep.refl gloas slot)
      KeepStep.trans (fun _ _ _ ok => ?_) ops.proposerSlashedOk)
      (foldlM_ok_rel (KeepStep gloas slot) (KeepStep.refl gloas slot) KeepStep.trans
        (fun _ _ _ ok => ?_) ops.attesterSlashedOk)
    · exact keepStep_slashValidator (slashValidator_of_processProposerSlashing ok)
    · exact foldlM_slashIfSlashable_rel (KeepStep gloas slot) (KeepStep.refl gloas slot)
        KeepStep.trans (fun _ _ slashedOk => keepStep_slashValidator slashedOk)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
  have keep := inputKeep.trans slashKeep
  have sizeEq : ops.attesterSlashed.validators.data.size = pre.validators.data.size :=
    slashed.2.1.trans started.validators_size_eq
  have frame : BlockFrame pre ops.attesterSlashed :=
    (frame_operationsInput started).trans slashed.2.2.2
  have firstBalances := balances_ge_of_kept
    (EffectiveKept.trans input.1 slashed.1 input.2.1) sizeEq balances
  -- The attestations start where they read the attesters of the state before the block.
  have indices : ∀ attestation ∈ block.body.attestations.data,
      getAttestingIndices config ops.attesterSlashed attestation =
        getAttestingIndices config pre attestation :=
    fun attestation member => getAttestingIndices_attestationsStart apart started
      ops.proposerSlashedOk ops.attesterSlashedOk ops.attestedOk (Array.mem_toList_iff.mpr member)
  obtain ⟨withdrawal, gains⟩ :=
    attestations_gains (gloas := gloas) indices firstBalances votes
      block.body.attestations.data.toList (fun _ member => Array.mem_toList_iff.mp member) rfl rfl
      frame.slot frame.blockRoots ops.attestedOk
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
  have last := slotPayment_of_frame (gloas := gloas)
    (exitsBuilder.trans (changesBuilder.trans syncBuilder)) slot
  -- A fresh voter of the block is a fresh voter of its attestations.
  have within : freshVoters voters slot ⟨fork, pre⟩ ⟨fork, run.result⟩ ⊆
      freshVoters voters slot ⟨fork, ops.attesterSlashed⟩ ⟨fork, ops.attested⟩ := by
    intro i member
    obtain ⟨inside, before, after⟩ := mem_freshVoters.mp member
    exact mem_freshVoters.mpr ⟨inside, fun voted => before (voted.of_blockFrame frame),
      after.of_blockFrame tailFrame⟩
  have fewer := Finset.sum_le_sum_of_subset (f := balance) within
  rw [last]
  rcases keep.2 other with same | empty
  · rw [← same]
    by_cases positive : 0 < (slotPayment ops.attesterSlashed gloas slot).withdrawal.amount.toNat
    · refine .inr ⟨by rw [withdrawal], ?_⟩
      have := gains positive
      unfold Models.stake at this ⊢
      omega
    · left
      rw [withdrawal]
      omega
  · left
    rw [withdrawal, empty]
    rfl

/-! ## The lower bound: a slot and a step -/

/-- From Gloas, one slot keeps the payment of a slot and lets no validator start to vote.

Else that payment is empty: at a new epoch it leaves the window, or comes in empty. -/
private theorem slot_payment {fork : Fork} (gloas : .glamsterdam ≤ fork)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) (slot : Slot) :
    slotPayment after gloas slot = .empty ∨ (slotPayment after gloas slot =
      slotPayment state gloas slot ∧ ∀ v, Voted after slot v → Voted state slot v) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := builderFrame_processSlot run.cachedOk
  obtain ⟨cachedPrevious, cachedCurrent⟩ := processSlot_participation run.cachedOk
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
    refine .inr ⟨?_, fun v ⟨altair, current, flags, sideAt, found, nonzero⟩ => ?_⟩
    · simp only [slotPayment, located, paymentAt, same, cachedFrame.payments]
    · rw [paymentSide_congr epoch] at sideAt
      have read : recentParticipation run.result altair current =
          recentParticipation state altair current := by
        change recentParticipation run.epoched altair current = _
        rw [same]
        cases current
        · exact congrFun cachedPrevious altair
        · exact congrFun cachedCurrent altair
      rw [read] at found
      exact ⟨altair, current, flags, sideAt, found, nonzero⟩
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
    simp only [slotPayment, located, second, read,
      paymentAt_shiftPayments_late shifted (Nat.le_add_right _ _)]
  by_cases previous : computeEpochAtSlot preset slot = getPreviousEpoch run.result
  swap
  · -- A slot of an older epoch has left the window.
    left
    have located : slotPaymentPosition run.result slot = none := by
      unfold slotPaymentPosition
      simp [current, previous]
    simp only [slotPayment, located]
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
  refine ⟨?_, fun v ⟨altair, epoch, flags, sideAt, found, nonzero⟩ => ?_⟩
  · simp only [slotPayment, located, locatedBefore, second, read, UInt64.toNat_mod,
      paymentAt_shiftPayments_early shifted offset, pendingRead, Nat.add_comm]
  have sideAfter : paymentSide run.result slot = some false := by
    unfold paymentSide
    simp [previous, distinct]
  have sideBefore : paymentSide state slot = some true := by
    unfold paymentSide
    simp [ending]
  change paymentSide run.result slot = some epoch at sideAt
  rw [sideAfter, Option.some.injEq] at sideAt
  subst sideAt
  refine ⟨altair, true, flags, sideBefore, ?_, nonzero⟩
  have epochedAltair := epochedOk
  rw [processEpoch_of_altair altair] at epochedAltair
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ := processEpochAltair_split epochedAltair
  obtain ⟨-, -, -, -, -, -, -, -, -, justifiedCurrent⟩ :=
    processJustificationAndFinalization_keeps justifiedOk
  -- The rotation makes the flags of the ending epoch previous, and keeps the old positions.
  rcases (tail.flags altair v.toNat flags).1 found with rotated | ⟨zero, -⟩
  · rcases (head.flags altair v.toNat flags).2 rotated with old | ⟨zero, -⟩
    · rw [justifiedCurrent, cachedCurrent] at old
      exact old
    · exact absurd zero nonzero
  · exact absurd zero nonzero

/-- From Gloas, the payment of a slot is empty, or it is `payment` and its voters vote in `voted`.
-/
private def PaymentKept {fork : Fork} (slot : Slot) (payment : BuilderPendingPayment)
    (voted : ValidatorIndex → Prop) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) : Prop :=
  slotPayment state gloas slot = .empty ∨
    (slotPayment state gloas slot = payment ∧ ∀ v, Voted state slot v → voted v)

/-- The upgrade to PQ keeps the payment of a slot or empties it, and starts no vote. -/
private theorem PaymentKept.upgradeToPq {slot : Slot} {payment : BuilderPendingPayment}
    {voted : ValidatorIndex → Prop} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (held : PaymentKept slot payment voted pre (by decide)) :
    PaymentKept slot payment voted post (by decide) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, same⟩ := upgradeToPq_ok_iff.mp upgraded
  have position : slotPaymentPosition post slot = slotPaymentPosition pre slot := by
    subst same
    rfl
  -- The upgrade keeps the payment of the slot, or empties it.
  have kept : slotPayment post (by decide) slot = slotPayment pre (by decide) slot ∨
      slotPayment post (by decide) slot = .empty := by
    unfold slotPayment
    rw [position]
    cases slotPaymentPosition pre slot with
    | none => exact .inl rfl
    | some place => exact paymentAt_upgradeToPq upgraded place.toNat
  rcases kept with kept | cleared
  · rcases held with empty | ⟨equal, back⟩
    · exact .inl (kept.trans empty)
    · refine .inr ⟨kept.trans equal, fun v votedAfter => back v ?_⟩
      -- The upgrade copies the flags and the slot, so a vote after it was one before it.
      obtain ⟨_, current, flags, side, found, nonzero⟩ := votedAfter
      subst same
      exact ⟨by decide, current, flags, side, by cases current <;> exact found, nonzero⟩
  · exact .inl cleared

/-- An upgrade keeps the payment of a slot or empties it, and starts no vote. -/
private theorem upgradeNext_gains {slot : Slot} {payment : BuilderPendingPayment}
    {voted : ValidatorIndex → Prop} {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The payment is kept at `pre` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ pre.fork, PaymentKept slot payment voted pre.state gloas)
    -- The next upgrade takes `pre` to `post`.
    (computed : upgradeNext config checks pre = .ok post) :
    -- The payment is then kept at `post` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ post.val.fork,
      PaymentKept slot payment voted post.val.state gloas := by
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
           unfold slotPayment
           split
           · exact paymentAt_of_replicate (upgradeToGloas_builderFields upgraded).1 _
           · rfl)
        | (intro _
           obtain rfl := upgradeToHeze_ok_iff.mp upgraded
           -- The upgrade to Heze copies the payments, the flags and the registry.
           have same : slotPayment (upgradeHezeFields config state) (by decide) slot =
               slotPayment state (by decide) slot := rfl
           refine (holds (Nat.le_refl _)).imp (fun empty => same.trans empty)
             (And.imp (fun equal => same.trans equal) fun back v votedAfter => back v ?_)
           obtain ⟨_, current, flags, side, found, nonzero⟩ := votedAfter
           exact ⟨show Fork.altair ≤ Fork.glamsterdam by decide, current, flags, side,
             by cases current <;> exact found, nonzero⟩)
        | (intro _
           exact PaymentKept.upgradeToPq upgraded
             (holds (show Fork.glamsterdam ≤ Fork.hegota by decide))))

/-- From Gloas, a step after a slot empties its payment, or keeps its amount.

When it keeps it, the payment gains at least the balances of the voters that it makes vote. -/
private theorem step_gains
    -- The ring of RANDAO mixes spans more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A step of a run takes `u` to `w`.
    {u w : ForkedBeaconState preset} (step : Step config checks u w) {slot : Slot}
    -- The fork of `u` is Gloas or later.
    (gloas : .glamsterdam ≤ u.fork)
    -- The step starts after the slot.
    (started : slot.toNat < u.state.slot.toNat)
    {voters : Finset ValidatorIndex} {balance : ValidatorIndex → Nat}
    -- Each voter has an effective balance at least its balance.
    (balances : ∀ i ∈ voters, ∀ validator : Validator,
      u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- A vote of a voter in the step, for a slot of the epoch of `slot`, is at `slot`.
    (votes : ∀ i ∈ voters, ∀ data, (i, data) ∈ step.votes →
      computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It is also for the block of its own slot, read before the step.
        data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true) :
    -- The payment empties, or keeps its amount and gains the balances of the fresh voters.
    Gains voters balance slot u w := by
  have gloasAfter : .glamsterdam ≤ w.fork := Nat.le_trans gloas step.chainStep.fork_le
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    -- The slot and the upgrades either empty the payment, or keep it and let no one vote.
    have kept := processUpgrades_induction
      (property := fun forked => ∀ gloas' : .glamsterdam ≤ forked.fork,
        PaymentKept slot (slotPayment u.state gloas slot) (Voted u.state slot) forked.state gloas')
      (fun held stepOk => upgradeNext_gains held stepOk)
      (forked := ⟨u.fork, advanced⟩)
      (fun gloas' => slot_payment gloas' advancedOk slot)
      upgraded
    rcases kept gloasAfter with empty | ⟨same, back⟩
    · left
      rw [slotPaymentAmount_eq w slot gloasAfter, empty]
      rfl
    · right
      have none : freshVoters voters slot u w = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i member => by
          obtain ⟨-, no, yes⟩ := mem_freshVoters.mp member
          exact no (back i yes)
      refine ⟨by rw [slotPaymentAmount_eq w slot gloasAfter, slotPaymentAmount_eq u slot gloas,
        same], ?_⟩
      rw [none, slotPaymentWeight_eq u slot gloas, slotPaymentWeight_eq w slot gloasAfter,
        weightAt_eq_slotPayment, weightAt_eq_slotPayment, same]
      simp [Models.stake]
  | @block fork before _ engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have other : slot ≠ before.slot := fun same => by
      rw [same] at started
      exact Nat.lt_irrefl _ started
    rcases block_gains apart gloas blockRun.processedOk other balances votes with
      zero | ⟨amount, weight⟩
    · left
      rw [slotPaymentAmount_eq _ slot gloasAfter]
      exact zero
    · right
      rw [slotPaymentAmount_eq _ slot gloasAfter, slotPaymentAmount_eq _ slot gloas,
        slotPaymentWeight_eq _ slot gloas, slotPaymentWeight_eq _ slot gloasAfter,
        weightAt_eq_slotPayment, weightAt_eq_slotPayment]
      exact ⟨amount, weight⟩

/-- From Gloas, a run after a slot empties its payment, or keeps its amount.

When it keeps it, the payment gains at least the balances of the voters that it makes vote. -/
private theorem run_gains {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`, and `slot` is the slot of the payment.
    (run : Run config checks x y) (slot : Slot)
    -- The ring of RANDAO mixes spans more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork of `x` is Gloas or later.
    (gloas : .glamsterdam ≤ x.fork)
    -- The run starts after the slot.
    (started : slot.toNat < x.state.slot.toNat)
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat) :
    -- A vote of a voter in the run, for a slot of the epoch of `slot`, is at `slot`.
    (∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ data, (i, data) ∈ step.votes →
        computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It is also for the block of its own slot, read before the step.
        data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true) →
    -- Before each step, each voter has an effective balance at least its balance.
    (∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat) →
    -- The payment empties, or keeps its amount and gains the balances of the fresh voters.
    Gains voters balance slot x y := by
  induction run with
  | nil =>
    intro _ _
    refine .inr ⟨rfl, ?_⟩
    rw [stake_freshVoters_self]
    exact Nat.le_refl _
  | @snoc u w pre step ih =>
    intro sameSlot balanceLe
    have before := ih
      (fun i member u' w' step' contains => sameSlot i member u' w' step' (.earlier contains step))
      (fun i member u' w' step' contains => balanceLe i member u' w' step' (.earlier contains step))
    have gloasMiddle : .glamsterdam ≤ u.fork :=
      Nat.le_trans gloas (fork_le_of_chainSteps pre.chainSteps)
    have startedMiddle : slot.toNat < u.state.slot.toNat := Nat.lt_of_lt_of_le started pre.slot_le
    exact before.trans (step_gains apart step gloasMiddle startedMiddle
      (fun i member => balanceLe i member u w step (.last pre step))
      (fun i member => sameSlot i member u w step (.last pre step)))

/-- The flags of a validator in the registry are its byte on the side of the slot. -/
private theorem slotEpochFlags_eq {forked : ForkedBeaconState preset} {slot : Slot}
    {v : ValidatorIndex} (altair : .altair ≤ forked.fork) {current : Bool}
    (side : paymentSide forked.state slot = some current)
    (inside : v.toNat < forked.state.validators.data.size) :
    forked.slotEpochFlags slot v =
      (recentParticipation forked.state altair current).data[v.toNat]? := by
  unfold ForkedBeaconState.slotEpochFlags
  rw [dite_eq_left altair, ite_eq_left inside]
  unfold paymentSide at side
  unfold recentParticipation
  by_cases here : computeEpochAtSlot preset slot = getCurrentEpoch forked.state
  · rw [ite_eq_left here] at side ⊢
    obtain rfl := (Option.some.inj side).symm
    rfl
  · rw [ite_eq_right here] at side ⊢
    by_cases previous : computeEpochAtSlot preset slot = getPreviousEpoch forked.state
    · rw [ite_eq_left previous] at side ⊢
      obtain rfl := (Option.some.inj side).symm
      rfl
    · rw [ite_eq_right previous] at side
      cases side

/-- A validator with flags in the epoch of a slot is in the registry. -/
private theorem inside_of_slotEpochFlags {forked : ForkedBeaconState preset} {slot : Slot}
    {v : ValidatorIndex} {flags : ParticipationFlags}
    (found : forked.slotEpochFlags slot v = some flags) :
    v.toNat < forked.state.validators.data.size := by
  unfold ForkedBeaconState.slotEpochFlags at found
  split at found
  · split at found
    · assumption
    · cases found
  · cases found

/-- A validator with flags in the epoch of a slot has the slot in the window. -/
private theorem side_of_slotEpochFlags {forked : ForkedBeaconState preset} {slot : Slot}
    {v : ValidatorIndex} {flags : ParticipationFlags}
    (found : forked.slotEpochFlags slot v = some flags) :
    ∃ current, paymentSide forked.state slot = some current := by
  unfold ForkedBeaconState.slotEpochFlags at found
  unfold paymentSide
  split at found
  · split at found
    · by_cases here : computeEpochAtSlot preset slot = getCurrentEpoch forked.state
      · exact ⟨true, ite_eq_left here⟩
      · rw [ite_eq_right here] at found
        by_cases previous : computeEpochAtSlot preset slot = getPreviousEpoch forked.state
        · exact ⟨false, by rw [ite_eq_right here, ite_eq_left previous]⟩
        · rw [ite_eq_right previous] at found
          cases found
    · cases found
  · cases found

/-- From Gloas, the weight of the payment of a slot grows by the stake of its new same-slot voters.

The run starts after the slot, and the payment keeps a positive amount to its end. -/
theorem Run.slotPaymentWeight_ge {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`, and `slot` is the slot of the payment.
    (run : Run config checks x y) (slot : Slot)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart :
      -- A block's RANDAO step thus never writes a mix that the seeds of its votes read.
      preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork of `x` is Gloas or later.
    (gloas : .glamsterdam ≤ x.fork)
    -- The run starts after the slot, so no block of the run writes the bid of the slot.
    (started : slot < x.state.slot)
    -- The payment still has an amount at `y`: no payload paid it and no slashing cancelled it.
    (funded : 0 < y.slotPaymentAmount slot)
    -- Take some voters, and a balance for each of them.
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat)
    -- At `x`, each voter is in the registry with no flag in the epoch of the slot.
    (unflagged : ∀ i ∈ voters, x.slotEpochFlags slot i = some 0)
    -- At `y`, each voter has a flag in the epoch of the slot.
    (flagged : ∀ i ∈ voters, ∃ flags, y.slotEpochFlags slot i = some flags ∧ flags ≠ 0)
    -- Each vote of a voter in a block of the run, for a slot of that epoch, is for that slot.
    (sameSlot : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ data, (i, data) ∈ step.votes →
        computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It is at the slot, and for the block of the slot, read before the block.
        data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true)
    -- Before each step of the run, each voter has an effective balance at least its balance.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat) :
    -- The weight grows by at least the balances of the voters.
    x.slotPaymentWeight slot + Models.stake balance voters ≤ y.slotPaymentWeight slot := by
  have gloasEnd : .glamsterdam ≤ y.fork := Nat.le_trans gloas (fork_le_of_chainSteps run.chainSteps)
  rcases run_gains run slot apart gloas (UInt64.lt_iff_toNat_lt.mp started) voters balance
    sameSlot balanceLe with zero | ⟨-, weight⟩
  · omega
  -- Each voter has no vote at `x` and one at `y`, so all of them are fresh.
  have all : freshVoters voters slot x y = voters := by
    refine Finset.Subset.antisymm (fun i member => (mem_freshVoters.mp member).1) ?_
    intro i member
    refine mem_freshVoters.mpr ⟨member, fun voted => ?_, ?_⟩
    · obtain ⟨altair, current, value, side, found, nonzero⟩ := voted
      have zero := unflagged i member
      rw [slotEpochFlags_eq altair side (inside_of_slotEpochFlags zero), found] at zero
      exact nonzero (Option.some.inj zero)
    · obtain ⟨value, found, nonzero⟩ := flagged i member
      obtain ⟨current, side⟩ := side_of_slotEpochFlags found
      have altair : .altair ≤ y.fork := Nat.le_trans (by decide) gloasEnd
      rw [slotEpochFlags_eq altair side (inside_of_slotEpochFlags found)] at found
      exact ⟨altair, current, value, side, found, nonzero⟩
  rw [all] at weight
  exact weight

end EthLib.Consensus
