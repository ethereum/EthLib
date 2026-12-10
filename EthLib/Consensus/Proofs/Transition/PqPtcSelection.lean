module

public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: fresh PQ committee recomputation preserves the Heze prefix

Effective balances and balance-weighted draws agree across the PQ upgrade on identical inputs.

Recomputing a payload timeliness committee at PQ therefore yields the cut prefix of Heze's.

Source: [EIP-8530][eip-8530].

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md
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

/-- The Heze and PQ search branches consume the same draw stream at a fixed requested size. -/
theorem balanceWeightedSearch_pq_eq_hegota (indices : Array ValidatorIndex) (balances : Array Gwei)
    (order : Nat → Nat) (seed : Bytes32) (size : Nat)
    (selected : Array ValidatorIndex) (bound : selected.size ≤ size) (i : Nat)
    (random : { r : Bytes32 // r = drawHash .hegota seed i }) :
    balanceWeightedSearch preset .pq indices balances order seed size selected bound i
        ⟨random.val, random.property⟩ =
      balanceWeightedSearch preset .hegota indices balances order seed size selected bound i
        random := by
  obtain ⟨fuel, measure⟩ : ∃ fuel, fuel = 2 ^ 64 - i := ⟨_, rfl⟩
  induction fuel using Nat.strongRecOn generalizing i selected random with
  | _ fuel ih =>
    rw [balanceWeightedSearch, balanceWeightedSearch]
    by_cases full : selected.size = size
    · rw [dite_eq_left full, dite_eq_left full]
    · rw [dite_eq_right full, dite_eq_right full]; simp only [bind, Except.bind]
      have drawEq : drawAccepts preset .pq random.val i
          (balances.getD (order (i % indices.size)) 0) =
          drawAccepts preset .hegota random.val i
            (balances.getD (order (i % indices.size)) 0) := rfl
      rw [drawEq]
      cases drawAccepts preset .hegota random.val i
          (balances.getD (order (i % indices.size)) 0) with
      | error _ => rfl
      | ok accepted =>
        dsimp only
        by_cases next : i + 1 < 2 ^ 64
        · rw [ite_eq_left next, ite_eq_left next]
          apply ih (2 ^ 64 - (i + 1)) (by omega)
          rfl
        · rw [ite_eq_right next, ite_eq_right next]

/-- On identical inputs, balance-weighted selection agrees across the PQ upgrade. -/
theorem computeBalanceWeightedSelection_upgradeToPq {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok post)
    (indices : Array ValidatorIndex) (seed : Bytes32) (size : UInt64) (shuffled : Bool) :
    computeBalanceWeightedSelection post indices seed size shuffled =
      computeBalanceWeightedSelection pre indices seed size shuffled := by
  have reads :
      (fun index => (do return (← getValidator post index).effectiveBalance :
        Except AccessorError Gwei)) =
      (fun index => (do return (← getValidator pre index).effectiveBalance :
        Except AccessorError Gwei)) := funext (getValidator_effectiveBalance_upgradeToPq upgraded)
  unfold computeBalanceWeightedSelection
  rw [reads]
  by_cases empty : indices.size = 0
  · simp only [empty, ↓reduceIte, bind, Except.bind, throw, throwThe,
      MonadExcept.throw, MonadExceptOf.throw]
  · by_cases fits : indices.size < 2 ^ 64
    · simp only [empty, fits, ↓reduceIte]
      cases mapped : indices.mapM (fun index =>
          (do return (← getValidator pre index).effectiveBalance :
          Except AccessorError Gwei)) with
      | error _ => simp only [bind, Except.bind]
      | ok balances =>
        dsimp only [bind, Except.bind]
        by_cases guard : shuffled ∧ size ≠ 0 ∧ 1099511627776 < indices.size
        · simp [guard.1, guard.2.1, guard.2.2, throw, throwThe,
            MonadExcept.throw, MonadExceptOf.throw]
        · simp only [guard, ↓reduceIte]
          exact balanceWeightedSearch_pq_eq_hegota indices balances _ seed size.toNat #[]
            (Nat.zero_le _) 0 ⟨drawHash .hegota seed 0, rfl⟩
    · simp only [empty, fits, ↓reduceIte, bind, Except.bind, throw, throwThe,
        MonadExcept.throw, MonadExceptOf.throw]

/-- A fresh PQ committee for identical inputs is the cut prefix of Heze's committee. -/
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
