module

public import EthLib.Consensus.Proofs.DepositPubkey
public import EthLib.Consensus.Proofs.Transition.UpgradePq.Builders

/-!
# Proofs: the key of each builder across the upgrade to PQ

The upgrade keeps each builder in its place, and these theorems read one builder.

A builder that registered takes the leanXMSS key of its latest registration.

Another one takes the key derived from its BLS key, and becomes withdrawable now, unless sooner.

Either way its 48-byte key is the request form of its leanXMSS key.

[EIP-8530, Key Migration][eip] specifies the upgrade.

[eip]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss

variable {preset : Preset}

/-- The builders at PQ are as many as at Heze. -/
theorem computeBuilders_size (pre : BeaconState preset .hegota) :
    (computeBuilders pre).data.size = (pre.builders (by decide)).data.size := by
  simp [computeBuilders]

/-- The builder at a position at PQ, from the builder at that position at Heze.

The latest registration of its key gives its leanXMSS key; else its BLS key gives a derived one.

Without a registration, it becomes withdrawable at the current epoch, unless sooner.

Every other field stays. -/
theorem computeBuilders_getElem (pre : BeaconState preset .hegota) (i : Nat)
    (inside : i < (pre.builders (by decide)).data.size) :
    (computeBuilders pre).data[i]'((computeBuilders_size pre).symm ▸ inside) =
      match (getBuilderPqRegistrations pre).findRev?
          (·.builderPubkey == ((pre.builders (by decide)).data[i]).pubkey) with
      | some registration =>
        { (pre.builders (by decide)).data[i] with
          pubkey := requestPubkey ⟨pqKey registration.pqData⟩
          xmssPubkey := ⟨pqKey registration.pqData⟩ }
      | none =>
        { (pre.builders (by decide)).data[i] with
          pubkey := requestPubkey
            (computeLegacyXmssPubkey ((pre.builders (by decide)).data[i]).pubkey.bytes)
          withdrawableEpoch := min ((pre.builders (by decide)).data[i]).withdrawableEpoch
            (getCurrentEpoch pre)
          xmssPubkey :=
            computeLegacyXmssPubkey ((pre.builders (by decide)).data[i]).pubkey.bytes } := by
  simp only [computeBuilders, Array.getElem_map]
  rfl

/-- At PQ the 48-byte key of every builder is the request form of its leanXMSS key. -/
theorem computeBuilders_pubkey (pre : BeaconState preset .hegota) :
    ∀ builder ∈ (computeBuilders pre).data, builder.pubkey = requestPubkey builder.xmssPubkey := by
  intro builder mem
  simp only [computeBuilders, Array.mem_map] at mem
  obtain ⟨old, _, rfl⟩ := mem
  split <;> rfl

/-- At PQ a builder that did not register has the key derived from its BLS key.

It is withdrawable no later than the epoch of the upgrade. -/
theorem computeBuilders_unregistered (pre : BeaconState preset .hegota) (i : Nat)
    (inside : i < (pre.builders (by decide)).data.size)
    (unregistered : ∀ registration ∈ getBuilderPqRegistrations pre,
      registration.builderPubkey ≠ ((pre.builders (by decide)).data[i]).pubkey) :
    ((computeBuilders pre).data[i]'((computeBuilders_size pre).symm ▸ inside)).xmssPubkey =
        computeLegacyXmssPubkey ((pre.builders (by decide)).data[i]).pubkey.bytes ∧
      ((computeBuilders pre).data[i]'((computeBuilders_size pre).symm ▸ inside)).withdrawableEpoch
        ≤ getCurrentEpoch pre := by
  rw [computeBuilders_getElem pre i inside]
  have none : (getBuilderPqRegistrations pre).findRev?
      (·.builderPubkey == ((pre.builders (by decide)).data[i]).pubkey) = none := by
    rw [Array.findRev?_eq_find?_reverse, Array.find?_eq_none]
    intro registration mem
    simpa using unregistered registration (Array.mem_reverse.mp mem)
  rw [none]
  refine ⟨rfl, ?_⟩
  show min _ _ ≤ _
  rw [UInt64.min_def]
  split
  · assumption
  · exact UInt64.le_refl _

end EthLib.Consensus
