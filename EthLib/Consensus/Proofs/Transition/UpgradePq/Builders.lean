module

public import EthLib.Consensus.Transition.UpgradePq

/-!
# Proofs: the builder registry after the upgrade to PQ

The builders of the PQ state that the upgrade of a Heze state returns, position by position.

[EIP-8530] states the rule: a builder with an eligible registration takes its leanXMSS key.

A registration is eligible unless its data is the legacy key of a builder of the state.

A builder without an eligible registration takes the key derived from its BLS key.

Its withdrawable epoch is then capped at the current epoch of the state being upgraded.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset}

/-- The registration that the step finds for a key is the last one of the state for that key.

A registration counts only if its key is not the legacy key of any builder of the state. -/
private theorem findRev?_getBuilderPqRegistrations (pre : BeaconState preset .hegota)
    (key : BLSPubkey) :
    (getBuilderPqRegistrations pre).findRev? (·.builderPubkey == key) =
      (pre.builderPqRegistrations (by decide)).data.findRev? fun r =>
        r.builderPubkey == key && !((pre.builders (by decide)).data.any fun b =>
          (computeLegacyXmssPubkey b.pubkey.bytes).bytes == r.pqData) := by
  simp only [getBuilderPqRegistrations, Array.findRev?_eq_find?_reverse]
  rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_reverse, Array.toList_reverse,
    Array.toList_filter, ← List.filter_reverse, List.find?_filter]
  congr 1
  funext r
  -- A key is the registered data exactly when its bytes are.
  have same (x : XMSSPubkey) : x = ⟨r.pqData⟩ ↔ x.bytes = r.pqData := by
    cases x
    simp
  rw [Bool.eq_iff_iff]
  simp [and_comm]
  intro _
  constructor
  · intro fresh i inside legacy
    exact fresh _ ((same _).mpr legacy) (Array.getElem_mem inside)
  · intro fresh x legacy member
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    exact fresh i inside ((same _).mp legacy)

/-- The step keeps the length of the registry, and updates each builder at its own position. -/
private theorem computeBuilders_getElem? (pre : BeaconState preset .hegota) :
    (computeBuilders pre).data.size = (pre.builders (by decide)).data.size ∧
    ∀ i : Fin (pre.builders (by decide)).data.size,
      let old := (pre.builders (by decide)).data[i]
      (computeBuilders pre).data[i.val]? = some
        (match (getBuilderPqRegistrations pre).findRev? (·.builderPubkey == old.pubkey) with
        | some r => { old with pubkey := requestPubkey ⟨r.pqData⟩ }
        | none => { old with
            pubkey := requestPubkey (computeLegacyXmssPubkey old.pubkey.bytes),
            withdrawableEpoch := min old.withdrawableEpoch (getCurrentEpoch pre) }) := by
  refine ⟨by simp [computeBuilders], fun i => ?_⟩
  simp only [computeBuilders, Array.getElem?_map, Array.getElem?_eq_getElem i.isLt,
    Option.map_some, Fin.getElem_fin]
  rfl

/-- A successful upgrade to PQ stores the builders that its step computes. -/
private theorem upgradeToPq_builders_eq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    post.builders (by decide) = computeBuilders pre := by
  unfold upgradeToPq at upgraded
  simp only [bind, Except.bind] at upgraded
  repeat (split at upgraded; · cases upgraded)
  simp only [pure, Except.pure, Except.ok.injEq] at upgraded
  subst upgraded
  rfl

/-- After a successful upgrade to PQ, the builder registry has the same length.

Each builder keeps its position, version, execution address, balance and deposit epoch.

A registration for its key is eligible unless its data is the legacy key of a builder of the state.

A builder with an eligible registration takes its last eligible registration's key in request form.

It then keeps its withdrawable epoch.

Without an eligible registration, it takes the request form of the key derived from its BLS key.

Its withdrawable epoch is then capped at the current epoch of the state being upgraded.

[EIP-8530] states the rule.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/
theorem upgradeToPq_builders {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    (post.builders (by decide)).data.size = (pre.builders (by decide)).data.size ∧
    ∀ i : Fin (pre.builders (by decide)).data.size,
      let old := (pre.builders (by decide)).data[i]
      let selected := (pre.builderPqRegistrations (by decide)).data.findRev? fun r =>
        r.builderPubkey == old.pubkey && !((pre.builders (by decide)).data.any fun b =>
          (computeLegacyXmssPubkey b.pubkey.bytes).bytes == r.pqData)
      match selected with
      | some r =>
        (post.builders (by decide)).data[i.val]? = some { old with
          pubkey := requestPubkey ⟨r.pqData⟩ }
      | none =>
        (post.builders (by decide)).data[i.val]? = some { old with
          pubkey := requestPubkey (computeLegacyXmssPubkey old.pubkey.bytes),
          withdrawableEpoch := min old.withdrawableEpoch (getCurrentEpoch pre) } := by
  rw [upgradeToPq_builders_eq upgraded]
  obtain ⟨size, each⟩ := computeBuilders_getElem? pre
  refine ⟨size, fun i => ?_⟩
  have entry := each i
  simp only at entry ⊢
  -- The step's registration is the selected one.
  rw [findRev?_getBuilderPqRegistrations] at entry
  split <;> rename_i selected <;> rw [selected] at entry <;> exact entry

end EthLib.Consensus
