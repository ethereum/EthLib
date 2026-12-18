module

public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: the builder registry at the upgrade to PQ

The builders of the PQ state that the upgrade of a Heze state returns, position by position.

[EIP-8530] gives a registered builder its registered leanXMSS key, in the request form.

[EIP-8483] lets a later registration of a builder key replace an earlier one.

A registration is eligible unless its data is the legacy key of a builder of the state.

A builder without an eligible registration takes the key derived from its BLS key.

Its withdrawable epoch is then capped at the current epoch of the state being upgraded.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset}

/-- The registration that the builder step of the upgrade finds for a key is its last eligible one.

A registration counts only if its data is not the legacy key of any builder of the state. -/
private theorem findRev?_getBuilderPqRegistrations (pre : BeaconState preset .hegota)
    (key : BLSPubkey) :
    (getBuilderPqRegistrations pre).findRev? (·.builderPubkey == key) =
      (pre.builderPqRegistrations (by decide)).data.findRev? fun r =>
        r.builderPubkey == key && !((pre.builders (by decide)).data.any fun b =>
          (computeLegacyXmssPubkey b.pubkey.bytes).bytes == pqKey r.pqData) := by
  simp only [getBuilderPqRegistrations, Array.findRev?_eq_find?_reverse]
  rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_reverse, Array.toList_reverse,
    Array.toList_filter, ← List.filter_reverse, List.find?_filter]
  congr 1
  funext r
  -- A key is the registered data exactly when its bytes are.
  have same (x : XMSSPubkey) : x = ⟨pqKey r.pqData⟩ ↔ x.bytes = pqKey r.pqData := by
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
        | some r => { old with
            pubkey := requestPubkey ⟨pqKey r.pqData⟩, xmssPubkey := ⟨pqKey r.pqData⟩ }
        | none => { old with
            pubkey := requestPubkey (computeLegacyXmssPubkey old.pubkey.bytes),
            withdrawableEpoch := min old.withdrawableEpoch (getCurrentEpoch pre),
            xmssPubkey := computeLegacyXmssPubkey old.pubkey.bytes }) := by
  refine ⟨by simp [computeBuilders], fun i => ?_⟩
  simp only [computeBuilders, Array.getElem?_map, Array.getElem?_eq_getElem i.isLt,
    Option.map_some, Fin.getElem_fin]
  rfl

/-- A successful upgrade to PQ stores the builders that its step computes. -/
private theorem upgradeToPq_builders_eq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    post.builders (by decide) = computeBuilders pre := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
  rfl

/-- A key that no registration names is not among the registered keys. -/
private theorem contains_eq_false_of_findRev? {regs : Array BuilderPQRegistration}
    {key : BLSPubkey} (none : regs.findRev? (·.builderPubkey == key) = none) :
    (regs.map (·.builderPubkey)).contains key = false := by
  rw [Array.findRev?_eq_find?_reverse, Array.find?_eq_none] at none
  rw [Bool.eq_false_iff]
  intro contained
  simp only [Array.contains_iff_mem, Array.mem_map] at contained
  obtain ⟨r, member, rfl⟩ := contained
  exact none r (Array.mem_reverse.mpr member) (by simp)

/-- After a successful upgrade to PQ, a builder that has started to exit is at the same position.

The builder there before had started to exit, or did not register. -/
theorem upgradeToPq_exited {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) {i : Nat}
    {builder : Builder} (found : (post.builders (by decide)).data[i]? = some builder)
    (exited : builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ old, (pre.builders (by decide)).data[i]? = some old ∧
      (old.withdrawableEpoch ≠ FAR_FUTURE_EPOCH ∨
        ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains old.pubkey = false) := by
  rw [upgradeToPq_builders_eq upgraded] at found
  obtain ⟨size, each⟩ := computeBuilders_getElem? pre
  have inside : i < (pre.builders (by decide)).data.size :=
    size ▸ (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨_, Array.getElem?_eq_getElem inside, ?_⟩
  have entry := each ⟨i, inside⟩
  simp only [Fin.getElem_fin] at entry
  rw [found, Option.some.injEq] at entry
  split at entry
  · -- A registered builder keeps its withdrawable epoch.
    exact .inl (by rw [entry] at exited; exact exited)
  · rename_i none
    exact .inr (contains_eq_false_of_findRev? none)

/-- After a successful upgrade to PQ, the builder registry has the same length.

Each builder keeps its position, version, execution address, balance and deposit epoch.

Its key and withdrawable epoch follow the rule of the module header. -/
theorem upgradeToPq_builders {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    (post.builders (by decide)).data.size = (pre.builders (by decide)).data.size ∧
    ∀ i : Fin (pre.builders (by decide)).data.size,
      let old := (pre.builders (by decide)).data[i]
      let selected := (pre.builderPqRegistrations (by decide)).data.findRev? fun r =>
        r.builderPubkey == old.pubkey && !((pre.builders (by decide)).data.any fun b =>
          (computeLegacyXmssPubkey b.pubkey.bytes).bytes == pqKey r.pqData)
      match selected with
      | some r =>
        (post.builders (by decide)).data[i.val]? = some { old with
          pubkey := requestPubkey ⟨pqKey r.pqData⟩, xmssPubkey := ⟨pqKey r.pqData⟩ }
      | none =>
        (post.builders (by decide)).data[i.val]? = some { old with
          pubkey := requestPubkey (computeLegacyXmssPubkey old.pubkey.bytes),
          withdrawableEpoch := min old.withdrawableEpoch (getCurrentEpoch pre),
          xmssPubkey := computeLegacyXmssPubkey old.pubkey.bytes } := by
  rw [upgradeToPq_builders_eq upgraded]
  obtain ⟨size, each⟩ := computeBuilders_getElem? pre
  refine ⟨size, fun i => ?_⟩
  have entry := each i
  simp only at entry ⊢
  -- The step's registration is the selected one.
  rw [findRev?_getBuilderPqRegistrations] at entry
  split <;> rename_i selected <;> rw [selected] at entry <;> exact entry

/-- If no two registrations name one builder key, a registration is the one selected for its key.

Its data must not be the legacy key of any builder of the state. -/
theorem findRev?_builderPqRegistrations_of_mem {pre : BeaconState preset .hegota}
    (owners : ((pre.builderPqRegistrations (by decide)).data.toList.map
      (·.builderPubkey)).Nodup)
    {registration : BuilderPQRegistration}
    (member : registration ∈ (pre.builderPqRegistrations (by decide)).data)
    (fresh : ∀ builder ∈ (pre.builders (by decide)).data,
      (computeLegacyXmssPubkey builder.pubkey.bytes).bytes ≠ pqKey registration.pqData) :
    ((pre.builderPqRegistrations (by decide)).data.findRev? fun r =>
      r.builderPubkey == registration.builderPubkey && !((pre.builders (by decide)).data.any
        fun b => (computeLegacyXmssPubkey b.pubkey.bytes).bytes == pqKey r.pqData)) =
      some registration := by
  rw [Array.findRev?_eq_find?_reverse]
  cases found : (pre.builderPqRegistrations (by decide)).data.reverse.find? _ with
  | some other =>
    -- The selected registration names the same key, so it is this one.
    --
    -- No two registrations name one key.
    have key := Array.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    have otherMember := Array.mem_reverse.mp (Array.mem_of_find?_eq_some found)
    rw [List.inj_on_of_nodup_map owners (Array.mem_toList_iff.mpr otherMember)
      (Array.mem_toList_iff.mpr member) key.1]
  | none =>
    -- The registration names its own key and is eligible, so the search cannot miss it.
    refine absurd ?_ (Array.find?_eq_none.mp found registration (Array.mem_reverse.mpr member))
    simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      Array.any_eq_false, beq_iff_eq]
    intro i inside equal
    exact fresh _ (Array.getElem_mem inside) equal

end EthLib.Consensus
