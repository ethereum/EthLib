module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Base.Proofs.Uint64
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the validator registry at the upgrade to PQ

The PQ data that each validator of a Heze state takes at the upgrade to PQ.

[EIP-8530] gives a registered validator its registered keys.

[EIP-8483] lets a later registration of a validator replace an earlier one.

A registration counts unless its key is the legacy key of a validator of the state.

A validator without one takes the keys derived from its BLS key, and exits by the current epoch.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
[EIP-8483]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config}

/-- A fold of the eligible insertions gives, at an index, the data of its last eligible registration.
-/
private theorem lookup_eq_last_eligible (rs : Array ValidatorPQRegistration)
    (eligible : ValidatorPQRegistration → Bool) (k : ValidatorIndex) :
    ((rs.filter eligible).foldl (fun (m : Std.TreeMap ValidatorIndex (Vector UInt8 64)) r =>
      m.insert r.validatorIndex r.pqData) {})[k]? =
    (rs.findRev? (fun r => r.validatorIndex == k && eligible r)).map (·.pqData) := by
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

/-- The PQ data of an index is that of the last eligible registration that names it.

A registration is eligible unless its key is the legacy key of a validator of the state. -/
theorem validatorPqData_getElem? (pre : BeaconState preset .hegota) (k : ValidatorIndex) :
    (validatorPqData pre)[k]? =
      ((pre.validatorPqRegistrations (by decide)).data.findRev? fun r =>
        r.validatorIndex == k && !(pre.validators.data.any fun v =>
          (computeLegacyXmssPubkey v.pubkey.bytes).bytes == pqKey r.pqData)).map (·.pqData) := by
  unfold validatorPqData getValidatorPqRegistrations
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

end EthLib.Consensus
