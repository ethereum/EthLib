module

public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Base.Proofs.Uint64
import Std.Data.TreeMap.Lemmas

/-!
# Validator registry at the PQ upgrade

The last eligible registration for an index supplies the keys of that validator.

[EIP-8530] describes the migration of validator keys.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

private theorem mapIdxM_ok_entries {α β ε : Type} {xs : Array α} {ys : Array β}
    {f : Nat → α → Except ε β} (mapped : xs.mapIdxM f = .ok ys) :
    ys.size = xs.size ∧ ∀ i : Fin xs.size,
      ∃ y, f i xs[i] = .ok y ∧ ys[i.val]? = some y := by
  -- The accumulator contains the successful result at each position already read.
  suffices loop : ∀ n j (inv : n + j = xs.size) (acc : Array β), acc.size = j →
      (∀ i : Fin xs.size, i.val < j → ∃ y, f i xs[i] = .ok y ∧ acc[i.val]? = some y) →
      Array.mapFinIdxM.map xs (fun i a _ => f i a) n j inv acc = .ok ys → _ by
    exact loop xs.size 0 rfl _ rfl (by intro i h; omega) mapped
  intro n
  induction n with
  | zero =>
    intro j inv acc size prior done
    cases done
    exact ⟨by omega, fun i => prior i (by have := i.isLt; omega)⟩
  | succ n ih =>
    intro j inv acc size prior done
    rw [Array.mapFinIdxM.map] at done
    obtain ⟨y, step, rest⟩ := bind_ok_iff.mp done
    refine ih (j + 1) _ (acc.push y) (by simp [size]) (fun i before => ?_) rest
    by_cases atEnd : i.val = j
    · exact ⟨y, by simpa [atEnd] using step, by rw [atEnd, ← size, Array.getElem?_push_size]⟩
    · obtain ⟨z, made, read⟩ := prior i (by omega)
      exact ⟨z, made, by simpa [Array.getElem?_push, size, atEnd] using read⟩

private theorem lookup_eq_last_eligible (rs : Array ValidatorPQRegistration)
    (eligible : ValidatorPQRegistration → Bool) (k : ValidatorIndex) :
    ((rs.filter eligible).foldl (fun (m : Std.TreeMap ValidatorIndex (Vector UInt8 64)) r =>
      m.insert r.validatorIndex r.pqData) {})[k]? =
    (rs.findRev? (fun r => r.validatorIndex.toNat == k.toNat && eligible r)).map (·.pqData) := by
  obtain ⟨rs⟩ := rs
  rw [← List.reverse_reverse rs]
  generalize rs.reverse = s
  induction s with
  | nil =>
    change ((#[] : Array ValidatorPQRegistration).filter eligible |>.foldl _ _)[k]? = _
    rw [Array.filter_empty, Array.foldl_empty, Std.TreeMap.getElem?_emptyc]
    simp
  | cons r s ih =>
    simp at ih
    cases keep : eligible r <;> by_cases key : r.validatorIndex = k <;>
      simp [keep, Std.TreeMap.getElem?_insert, UInt64.toNat_inj, key, ih]

private theorem lookup_registration (pre : BeaconState preset .hegota) (k : ValidatorIndex) :
    ((getValidatorPqRegistrations pre).foldl
      (fun (m : Std.TreeMap ValidatorIndex (Vector UInt8 64)) r =>
        m.insert r.validatorIndex r.pqData) {})[k]? =
    ((pre.validatorPqRegistrations (by decide)).data.findRev? fun r =>
      r.validatorIndex.toNat == k.toNat && !(pre.validators.data.any fun v =>
        (computeLegacyXmssPubkey v.pubkey.bytes).bytes == pqKey r.pqData)).map (·.pqData) := by
  unfold getValidatorPqRegistrations
  rw [lookup_eq_last_eligible]
  have eqKeys (r : ValidatorPQRegistration) :
      (pre.validators.data.map (computeLegacyXmssPubkey ·.pubkey.bytes)).contains ⟨pqKey r.pqData⟩ =
        pre.validators.data.any (fun v =>
          (computeLegacyXmssPubkey v.pubkey.bytes).bytes == pqKey r.pqData) := by
    rw [Array.contains_map]
    apply congrArg (pre.validators.data.any ·)
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      exact (congrArg XMSSPubkey.bytes h).symm
    · intro h
      exact congrArg XMSSPubkey.mk h.symm
  simp only [eqKeys]

/-- A successful PQ upgrade gives each validator the keys of its last eligible registration.

Without one, the validator takes legacy keys and exits by the current epoch of the pre-state.

For an unslashed validator without one, the current epoch plus the delay fits in 64 bits. -/
theorem upgradeToPq_validators (config : Config) (pre : BeaconState preset .hegota)
    (post : BeaconState preset .pq) (upgraded : upgradeToPq config pre = .ok post) :
    post.validators.data.size = pre.validators.data.size ∧
    ∀ i : Fin pre.validators.data.size,
      let old := pre.validators.data[i]
      let selected := (pre.validatorPqRegistrations (by decide)).data.findRev? fun r =>
        r.validatorIndex.toNat == i.val && !(pre.validators.data.any fun v =>
          (computeLegacyXmssPubkey v.pubkey.bytes).bytes == pqKey r.pqData)
      match selected with
      | some r =>
        let key : XMSSPubkey := ⟨pqKey r.pqData⟩
        post.validators.data[i.val]? = some { old with
          pubkey := requestPubkey key, xmssPubkey := key, vrfRoot := pqVrfRoot r.pqData }
      | none =>
        let epoch := getCurrentEpoch pre
        let delay := config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
        let key := computeLegacyXmssPubkey old.pubkey.bytes
        (old.slashed = false → epoch.toNat + delay.toNat < 2 ^ 64) ∧
        post.validators.data[i.val]? = some { old with
          pubkey := requestPubkey key, xmssPubkey := key,
          vrfRoot := computeLegacyVrfRoot old.pubkey.bytes,
          exitEpoch := min old.exitEpoch epoch,
          withdrawableEpoch := if old.slashed then old.withdrawableEpoch
            else min old.withdrawableEpoch (epoch + delay) } := by
  unfold upgradeToPq at upgraded
  obtain ⟨validators, made, rest⟩ := bind_ok_iff.mp upgraded
  obtain ⟨payments, _, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨withdrawals, _, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨window, _, done⟩ := bind_ok_iff.mp rest
  cases done
  clear upgraded
  unfold computeValidators at made
  obtain ⟨size, entries⟩ := mapIdxM_ok_entries made
  refine ⟨size, fun i => ?_⟩
  obtain ⟨y, step, read⟩ := entries i
  obtain ⟨k, converted, step⟩ := bind_ok_iff.mp step
  simp only [liftAccessor, liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at converted
  rw [lookup_registration, converted.2] at step
  dsimp only
  split <;> rename_i selected
  · simp only [selected, Option.map_some, pure, Except.pure, Except.ok.injEq] at step
    exact read.trans (congrArg some step.symm)
  · simp only [selected, Option.map_none] at step
    cases slashed : pre.validators.data[i].slashed with
    | true =>
      simp only [slashed, ↓reduceIte] at step ⊢
      simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at step
      exact ⟨by simp, read.trans (congrArg some step.symm)⟩
    | false =>
      simp only [slashed, Bool.false_eq_true, ↓reduceIte] at step ⊢
      obtain ⟨late, added, capped⟩ := bind_ok_iff.mp step
      simp only [liftAccessor, liftArith, mapError_ok_iff, addChecked_ok_iff] at added
      have sum := UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
      subst late
      simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at capped
      exact ⟨fun _ => added.1, read.trans (congrArg some capped.symm)⟩

end EthLib.Consensus
