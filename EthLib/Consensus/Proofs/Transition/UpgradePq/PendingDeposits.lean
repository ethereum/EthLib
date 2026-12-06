module

public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Base.Except

/-!
# Proofs: the pending deposits at the upgrade to PQ

The pending deposits of the PQ state that the upgrade of a Heze state returns.

The first validator in the Heze registry with the key of a deposit gives its new key.
-/

@[expose] public section

namespace EthLib.Consensus

variable {preset : Preset}

private theorem size_of_mapIdxM_ok {α β ε : Type} (xs : Array α) (f : Nat → α → Except ε β)
    {ys : Array β} (mapped : xs.mapIdxM f = .ok ys) : xs.size = ys.size := by
  -- Each remaining input adds one item to the accumulator.
  suffices loop : ∀ n j (inv : n + j = xs.size) (acc : Array β),
      Array.mapFinIdxM.map xs (fun i a _ => f i a) n j inv acc = .ok ys →
      n + acc.size = ys.size by
    simpa using loop xs.size 0 rfl _ mapped
  intro n
  induction n with
  | zero =>
    intro j inv acc done
    cases done
    simp
  | succ n ih =>
    intro j inv acc done
    rw [Array.mapFinIdxM.map] at done
    obtain ⟨b, _, rest⟩ := Base.bind_ok_iff.mp done
    have length := ih (j + 1) _ (acc.push b) rest
    simp only [Array.size_push] at length
    omega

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

/-- After a successful upgrade to PQ, each pending deposit keeps its position and all fields but
its key.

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
  unfold upgradeToPq at upgraded
  obtain ⟨validators, made, rest⟩ := Base.bind_ok_iff.mp upgraded
  obtain ⟨payments, _, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨withdrawals, _, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨window, _, done⟩ := Base.bind_ok_iff.mp rest
  cases done
  exact mapM_migrated_eq_computePendingDeposits (pre := pre) (validators := validators)
    (size_of_mapIdxM_ok _ _ made)

end EthLib.Consensus
