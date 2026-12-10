module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee

/-!
# Proofs: the PQ committee draw on the pre-fork inputs is the cut Heze committee

The PQ upgrade keeps every effective balance, so balance-weighted draws agree across it.

Take the same seed, active validators, shuffle and committee count at both forks.

The PQ draw of a payload timeliness committee then selects the first members of the Heze one.

This is why the upgrade may cut the committee window instead of drawing it again.

A draw from the upgraded state may differ, since the upgrade exits unregistered validators.

[EIP-8530][eip-8530] leaves the payload timeliness committee lookahead unchanged at the fork.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset}

/-- A registry read across the PQ upgrade returns the same effective balance or error. -/
theorem getValidator_effectiveBalance_upgradeToPq {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok post) (index : ValidatorIndex) :
    (do return (← getValidator post index).effectiveBalance : Except AccessorError Gwei) =
      (do return (← getValidator pre index).effectiveBalance : Except AccessorError Gwei) := by
  cases old : pre.validators.data[index.toNat]? with
  | none =>
    have new : post.validators.data[index.toNat]? = none := by
      apply Array.getElem?_eq_none_iff.mpr
      rw [upgradeToPq_validators_size upgraded]
      exact Array.getElem?_eq_none_iff.mp old
    simp only [getValidator, old, new, bind, Except.bind]
  | some validator =>
    obtain ⟨migrated, found, kept⟩ := upgradeToPq_validator upgraded old
    simp only [getValidator, old, found, bind, Except.bind, pure, Except.pure, kept.kept.2.1]

/-- On the same inputs, a balance-weighted selection agrees across the PQ upgrade. -/
theorem computeBalanceWeightedSelection_upgradeToPq {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok post)
    (indices : Array ValidatorIndex) (seed : Bytes32) (size : UInt64) (shuffled : Bool) :
    computeBalanceWeightedSelection post indices seed size shuffled =
      computeBalanceWeightedSelection pre indices seed size shuffled :=
  computeBalanceWeightedSelection_eq_of_reads (getValidator_effectiveBalance_upgradeToPq upgraded)
    (by decide) indices seed size shuffled

/-- On the same inputs, the PQ committee of a slot is the cut prefix of the Heze committee.

This assumes that the PQ committee is no larger than the Heze one. -/
theorem computePtcOf_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (fits : (ptcSize preset .pq).toNat ≤ (ptcSize preset .hegota).toNat)
    (slot : Slot) (epochSeed : Bytes32) (perSlot : UInt64)
    (active : Array ValidatorIndex) (shuffled : Array UInt64)
    {committee : PayloadTimelinessCommittee preset .hegota}
    (computed : computePtcOf pre slot epochSeed perSlot active shuffled = .ok committee) :
    computePtcOf post slot epochSeed perSlot active shuffled =
      .ok (cutPtc .pq fits committee) := by
  unfold computePtcOf at computed ⊢
  simp only [bind, Except.bind] at computed ⊢
  cases membersOk : slotCommitteeMembersOf preset slot perSlot active shuffled with
  | error _ => simp only [membersOk] at computed; cases computed
  | ok members =>
    simp only [membersOk] at computed
    dsimp only at computed ⊢
    rw [computeBalanceWeightedSelection_upgradeToPq upgraded]
    exact computeBalanceWeightedSelection_cutPtc fits computed

end EthLib.Consensus
