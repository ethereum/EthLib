module

public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: the pending deposits at the upgrade to PQ

The pending deposits of the PQ state that the upgrade of a Heze state returns.

The first validator in the Heze registry with the key of a deposit gives its new key.
-/

@[expose] public section

namespace EthLib.Consensus

variable {preset : Preset}

private theorem mapM_migrated_eq_computePendingDeposits {pre : BeaconState preset .hegota}
    {validators : Array Validator}
    (sameSize : pre.validators.data.size = validators.size) :
    (pre.pendingDeposits (by decide)).data.mapM (m := Option) (fun deposit =>
      match pre.validators.data.findIdx? (fun v => v.pubkey == deposit.pubkey) with
      | none => some deposit
      | some i => do
        let validator ← validators[i]?
        return { deposit with pubkey := requestPubkey validator.xmssPubkey }) =
      some (computePendingDeposits pre validators).data := by
  unfold computePendingDeposits
  apply Eq.trans _ (Array.mapM_pure (m := Option))
  congr 1
  funext deposit
  let old := pre.validators.data
  let p := fun (v : Validator) => v.pubkey == deposit.pubkey
  -- Projecting the pairs onto their first components recovers the whole old registry.
  have idx : (old.zip validators).findIdx? (p ∘ Prod.fst) = old.findIdx? p := by
    rw [← Array.findIdx?_map, Array.map_fst_zip (Nat.le_of_eq sameSize)]
  change (pre.validators.data.zip validators).findIdx? (fun v => v.1.pubkey == deposit.pubkey) =
    pre.validators.data.findIdx? (fun v => v.pubkey == deposit.pubkey) at idx
  rw [Array.find?_eq_bind_findIdx?_getElem?, idx]
  cases hit : pre.validators.data.findIdx? (fun v => v.pubkey == deposit.pubkey) with
  | none => rfl
  | some i =>
    have hi := (Array.findIdx?_eq_some_iff_getElem.mp hit).choose
    have hj : i < validators.size := sameSize ▸ hi
    have hz : i < (pre.validators.data.zip validators).size := by simpa [sameSize] using hj
    simp only [Option.bind_some, getElem?_pos (pre.validators.data.zip validators) i hz,
      getElem?_pos validators i hj, Array.getElem_zip]
    rfl

/-- After a successful upgrade to PQ, each pending deposit keeps its place and all but its key.

A deposit whose key a Heze validator holds selects the first such validator.

The deposit then names, in the request form, the leanXMSS key of that validator after the upgrade.

Another deposit stays unchanged. -/
theorem upgradeToPq_pendingDeposits {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    (pre.pendingDeposits (by decide)).data.mapM (m := Option) (fun deposit =>
      match pre.validators.data.findIdx? (fun v => v.pubkey == deposit.pubkey) with
      | none => some deposit
      | some i => do
        let validator ← post.validators.data[i]?
        return { deposit with pubkey := requestPubkey validator.xmssPubkey }) =
      some (post.pendingDeposits (by decide)).data := by
  obtain ⟨validators, -, -, -, -, made, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
  exact mapM_migrated_eq_computePendingDeposits (computeValidators_ok made).1.symm

end EthLib.Consensus
