module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# Proofs: exact EIP-8483 handoff of an occupied validator key

An occupied PQ key cannot be acquired by another validator before its holder releases it.

Releasing first and then acquiring hands the key off; reversing the order drops the acquisition.

Source: [EIP-8483][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/875fcf6d084c096195fec170310514444f537133/EIPS/eip-8483.md
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64

variable {preset : Preset} {fork : Fork}

/-- A validator PQ registration request that passes the validator lookup and credential guards. -/
private def handoffAuthorized (s : BeaconState preset fork) (q : ValidatorPQRegistrationRequest)
    (i : ValidatorIndex) : Prop :=
  ∃ p : Fin s.validators.data.size,
    findValidatorByPubkey s q.validatorPubkey = some p ∧
    liftAccessor (liftArith (ofNatChecked p.val)) = .ok i ∧
    (s.validators.data[p.val]'p.isLt).exitEpoch = FAR_FUTURE_EPOCH ∧
    hasExecutionWithdrawalCredential (s.validators.data[p.val]'p.isLt) = true ∧
    credentialAddress (s.validators.data[p.val]'p.isLt).withdrawalCredentials = q.sourceAddress

/-- Replacing the registration entry at `slot` with `(i, q.pqData)`. -/
private def handoffReplace (s : BeaconState preset fork) (h : .hegota ≤ fork ∧ fork < .pq)
    (slot : Nat) (i : ValidatorIndex) (q : ValidatorPQRegistrationRequest) :
    BeaconState preset fork :=
  { s with validatorPqRegistrations := fun _ =>
      ⟨(s.validatorPqRegistrations h).data.setIfInBounds slot ⟨i, q.pqData⟩⟩ }

/-- An authorized request for a free key updates the validator's existing registration slot. -/
private theorem handoff_step {s : BeaconState preset fork} {h : .hegota ≤ fork ∧ fork < .pq}
    {q : ValidatorPQRegistrationRequest} {i : ValidatorIndex} {slot : Nat}
    (ha : handoffAuthorized s q i)
    (hs : (s.validatorPqRegistrations h).data.findIdx? (·.validatorIndex == i) = some slot)
    (free : ∀ entry ∈ (s.validatorPqRegistrations h).data,
      pqKey entry.pqData ≠ pqKey q.pqData) :
    processValidatorPqRegistrationRequest s h q = .ok (handoffReplace s h slot i q) := by
  obtain ⟨p, found, cast, live, cred, owner⟩ := ha
  rw [Array.findIdx?_eq_map_findFinIdx?_val, Option.map_eq_some_iff] at hs
  obtain ⟨j, hit, index⟩ := hs
  have unused : ((s.validatorPqRegistrations h).data.any fun registration =>
      registration.validatorIndex != i &&
        pqKey registration.pqData == pqKey q.pqData) = false := by
    rw [Bool.eq_false_iff, ← Array.any_toList]
    intro existsMatch
    obtain ⟨entry, member, hm⟩ := List.any_eq_true.mp existsMatch
    exact free entry (by simpa using member) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm).2)
  have bound : slot < (s.validatorPqRegistrations h).data.size := index ▸ j.isLt
  unfold processValidatorPqRegistrationRequest
  simp [found, cast, live, cred, owner, unused, hit, handoffReplace, index, Array.setIfInBounds,
    bound, bind, Except.bind, pure, Except.pure]

/-- An authorized request whose key is held by another validator leaves the state unchanged. -/
private theorem handoff_blocked {s : BeaconState preset fork} {h : .hegota ≤ fork ∧ fork < .pq}
    {q : ValidatorPQRegistrationRequest} {i : ValidatorIndex}
    (ha : handoffAuthorized s q i) {entry : ValidatorPQRegistration}
    (hm : entry ∈ (s.validatorPqRegistrations h).data)
    (hother : entry.validatorIndex ≠ i)
    (hk : pqKey entry.pqData = pqKey q.pqData) :
    processValidatorPqRegistrationRequest s h q = .ok s := by
  obtain ⟨p, found, cast, live, cred, owner⟩ := ha
  have used : ((s.validatorPqRegistrations h).data.any fun registration =>
      registration.validatorIndex != i &&
        pqKey registration.pqData == pqKey q.pqData) = true := by
    rw [← Array.any_toList]
    exact List.any_eq_true.mpr ⟨entry, by simpa using hm, by simp [hother, hk]⟩
  unfold processValidatorPqRegistrationRequest
  simp [found, cast, live, cred, owner, used, bind, Except.bind, pure, Except.pure]

/-- Replacing a validator's entry keeps the sequence of registered validator indices unchanged. -/
private theorem handoff_indices_after_replace
    {s : BeaconState preset fork} {h : .hegota ≤ fork ∧ fork < .pq}
    {q : ValidatorPQRegistrationRequest} {i : ValidatorIndex} {slot : Nat}
    (selected : (s.validatorPqRegistrations h).data.findIdx?
      (·.validatorIndex == i) = some slot) :
    ((handoffReplace s h slot i q).validatorPqRegistrations h).data.map
      ValidatorPQRegistration.validatorIndex =
      (s.validatorPqRegistrations h).data.map ValidatorPQRegistration.validatorIndex := by
  rw [Array.findIdx?_eq_some_iff_getElem] at selected
  obtain ⟨bound, selected, _⟩ := selected
  simp only [handoffReplace, Array.map_setIfInBounds]
  apply Array.ext_getElem?
  intro k
  by_cases hk : k = slot
  · subst k
    simp [bound, beq_iff_eq.mp selected]
  · simp [Ne.symm hk]

/-- An occupied validator key moves in one ordered pair of requests and fails in reverse order.

The old key must have only its releasing slot as an occupant. -/
theorem pqValidatorKey_handoff (s : BeaconState preset fork) (h : .hegota ≤ fork ∧ fork < .pq)
    (release acquire : ValidatorPQRegistrationRequest) (a b : ValidatorIndex)
    (slotA slotB : Nat) (apart : a ≠ b)
    (ha : ∀ pair ∈ [(release, a), (acquire, b)],
      ∃ p : Fin s.validators.data.size,
        findValidatorByPubkey s pair.1.validatorPubkey = some p ∧
        liftAccessor (liftArith (ofNatChecked p.val)) = .ok pair.2 ∧
        (s.validators.data[p.val]'p.isLt).exitEpoch = FAR_FUTURE_EPOCH ∧
        hasExecutionWithdrawalCredential (s.validators.data[p.val]'p.isLt) = true ∧
        credentialAddress (s.validators.data[p.val]'p.isLt).withdrawalCredentials =
          pair.1.sourceAddress)
    (sa : (s.validatorPqRegistrations h).data.findIdx? (·.validatorIndex == a) = some slotA)
    (sb : (s.validatorPqRegistrations h).data.findIdx? (·.validatorIndex == b) = some slotB)
    (oldBound : slotA < (s.validatorPqRegistrations h).data.size)
    (oldKey : pqKey ((s.validatorPqRegistrations h).data[slotA]'oldBound).pqData =
      pqKey acquire.pqData)
    (unique : ∀ j (hj : j < (s.validatorPqRegistrations h).data.size), j ≠ slotA →
      pqKey ((s.validatorPqRegistrations h).data[j]'hj).pqData ≠ pqKey acquire.pqData)
    (fresh : ∀ entry ∈ (s.validatorPqRegistrations h).data,
      pqKey entry.pqData ≠ pqKey release.pqData) :
    let middle : BeaconState preset fork := { s with validatorPqRegistrations := fun _ =>
      ⟨(s.validatorPqRegistrations h).data.setIfInBounds slotA ⟨a, release.pqData⟩⟩ }
    (do
      let next ← processValidatorPqRegistrationRequest s h release
      processValidatorPqRegistrationRequest next h acquire) =
        .ok { middle with validatorPqRegistrations := fun _ =>
          ⟨(middle.validatorPqRegistrations h).data.setIfInBounds slotB ⟨b, acquire.pqData⟩⟩ } ∧
    (do
      let next ← processValidatorPqRegistrationRequest s h acquire
      processValidatorPqRegistrationRequest next h release) = .ok middle := by
  let middle := handoffReplace s h slotA a release
  have ar : handoffAuthorized s release a := ha (release, a) (by simp)
  have aq : handoffAuthorized s acquire b := ha (acquire, b) (by simp)
  have first := handoff_step ar sa fresh
  have slotAOwner : ((s.validatorPqRegistrations h).data[slotA]'oldBound).validatorIndex = a := by
    obtain ⟨_, hit, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp sa
    exact beq_iff_eq.mp hit
  have early := handoff_blocked aq (Array.getElem_mem oldBound) (slotAOwner ▸ apart) oldKey
  have keysApart : pqKey release.pqData ≠ pqKey acquire.pqData := by
    intro equal
    exact fresh _ (Array.getElem_mem oldBound) (oldKey.trans equal.symm)
  have indices := handoff_indices_after_replace (q := release) sa
  have sb' : (middle.validatorPqRegistrations h).data.findIdx? (·.validatorIndex == b) =
      some slotB := by
    have same := congrArg (fun xs : Array ValidatorIndex => xs.findIdx? (· == b)) indices
    simpa only [Array.findIdx?_map, Function.comp_def, sb] using same
  have available : ∀ entry ∈ (middle.validatorPqRegistrations h).data,
      pqKey entry.pqData ≠ pqKey acquire.pqData := by
    intro entry member
    obtain ⟨j, hj, eq⟩ := Array.mem_iff_getElem.mp member
    have within : j < (s.validatorPqRegistrations h).data.size := by
      simpa [middle, handoffReplace] using hj
    by_cases same : j = slotA
    · subst j
      have newEntry : (⟨a, release.pqData⟩ : ValidatorPQRegistration) = entry := by
        simpa [middle, handoffReplace, oldBound] using eq
      rw [← newEntry]
      exact keysApart
    · have unchanged : (s.validatorPqRegistrations h).data[j] = entry := by
        simpa [middle, handoffReplace, same, Ne.symm same, within] using eq
      rw [← unchanged]
      exact unique j within same
  have aq' : handoffAuthorized middle acquire b := aq
  have second := handoff_step aq' sb' available
  change (_ = Except.ok (handoffReplace middle h slotB b acquire)) ∧ (_ = Except.ok middle)
  constructor
  · simpa only [first, bind, Except.bind] using second
  · simpa only [early, bind, Except.bind] using first

end EthLib.Consensus
