module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.PqRegisteredKey

/-!
# Proofs: PQ pending deposits credit a registered validator exactly

Take a validator that the upgrade to PQ gave the key it registered.

Deposits then raise its balance by exactly the amount of those that name that key.

So the pending deposits of an epoch keep the sum of its balance and the amount queued for that key.

[EIP-7251][e7251] specifies the pending deposits.

[EIP-8530][migration] migrates registered keys and [says how deposits name keys][requests].

[e7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
[migration]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
[requests]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/

public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {pre : BeaconState preset .hegota} {post : BeaconState preset .pq} {position : Nat}
  {pqData : Vector UInt8 80}

/-- Deposits raise a registered validator's balance by exactly the amount of those naming its key.

It holds in any state whose keys extend those after the upgrade. -/
theorem foldlM_applyPendingDeposit_registeredKey {state after : BeaconState preset fork}
    {deposits : List PendingDeposit}
    -- The rules are those of Altair or later.
    (altair : .altair ≤ fork)
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- No two validator or two builder registrations share a key or an owner.
    (registrations : PqRegistrationsDistinct pre (by decide))
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- The upgrade gives that validator the registered PQ data `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- The keys after the upgrade are a prefix of the keys of `state`.
    (kept : validatorKeys post <+: validatorKeys state)
    -- The deposits, in order, take `state` to `after`.
    (applied : deposits.foldlM (applyPendingDeposit config checks) state = .ok after) :
    -- The balance at `position` grows by the amount of the deposits that name the key.
    actualBalanceAt { fork := fork, state := after } position =
      actualBalanceAt { fork := fork, state := state } position +
        pendingAmount (deposits.filter fun deposit =>
          depositRegistryKey fork deposit.pubkey == requestPubkey { bytes := pqKey pqData }) := by
  induction deposits generalizing state with
  | nil =>
    cases applied
    simp [pendingAmount]
  | cons deposit deposits ih =>
    rw [List.foldlM_cons, bind_ok_iff] at applied
    obtain ⟨middle, one, rest⟩ := applied
    rw [ih (kept.trans (frame_applyPendingDeposit one).pubkeysPrefix) rest]
    have found := findIdx?_registeredKey computed registrations inside registered kept
    obtain ⟨small, hit, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    by_cases same : depositRegistryKey fork deposit.pubkey = requestPubkey { bytes := pqKey pqData }
    · obtain ⟨index, atPosition, raised⟩ :=
        applyPendingDeposit_registeredKey computed registrations inside registered kept same one
      rw [actualBalanceAt_increaseBalance raised, atPosition]
      simp [pendingAmount, same, Nat.add_assoc]
    · -- A deposit to another key changes nothing, adds a validator after `position` or tops up
      -- another one.
      have unchanged : middle.balances.data[position]? = state.balances.data[position]? := by
        cases lookup : state.validators.data.findIdx?
            (·.pubkey == depositRegistryKey fork deposit.pubkey) with
        | none =>
          rcases applyPendingDeposit_new_cases lookup one with rfl | ⟨-, added⟩
          · rfl
          exact (addValidatorToRegistry_kept altair added small).2.1
        | some other =>
          refine applyPendingDeposit_known_others lookup one position ?_
          rintro rfl
          obtain ⟨_, otherKey, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp lookup
          exact same ((beq_iff_eq.mp otherKey).symm.trans (beq_iff_eq.mp hit))
      simp [actualBalanceAt, unchanged, same]

/-- Splitting a pending-deposit pass splits a filtered amount into applied and remaining. -/
private theorem pendingAmount_filter_split {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} (pass : PendingDepositsRun config checks state electra)
    (keep : PendingDeposit → Bool) :
    pendingAmount ((state.pendingDeposits electra).data.toList.filter keep) =
      pendingAmount (pass.applied.filter keep) +
        pendingAmount (pass.pending.data.toList.filter keep) := by
  have perm := ((pass.perm.filter keep).map (fun d => d.amount.toNat)).sum_eq
  rw [pass.split, pass.pushed]
  simp only [pendingAmount, List.filter_append, List.map_append, List.sum_append] at perm ⊢
  omega

/-- The pending deposits of an epoch keep a validator's balance plus the amount queued for its key.

The queued amount is the sum of the pending deposits that name the key it registered before PQ.

It holds in any state whose keys extend those after the upgrade. -/
theorem processPendingDeposits_registeredKey_conservation {state after : BeaconState preset fork}
    -- The rules are those of Electra or later.
    {electra : .pectra ≤ fork}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToPq config pre = .ok post)
    -- No two validator or two builder registrations share a key or an owner.
    (registrations : PqRegistrationsDistinct pre (by decide))
    -- The registry before the upgrade has a validator at `position`.
    (inside : position < pre.validators.data.size)
    -- The upgrade gives that validator the registered PQ data `pqData`.
    (registered : (validatorPqData pre)[position.toUInt64]? = some pqData)
    -- The keys after the upgrade are a prefix of the keys of `state`.
    (kept : validatorKeys post <+: validatorKeys state)
    -- The pending deposits of the epoch take `state` to `after`.
    (processed : processPendingDeposits config checks state electra = .ok after) :
    -- The balance at `position` plus the queued amount for the key is the same after.
    actualBalanceAt { fork := fork, state := after } position +
        pendingAmount ((after.pendingDeposits electra).data.toList.filter fun deposit =>
          depositRegistryKey fork deposit.pubkey == requestPubkey { bytes := pqKey pqData }) =
      actualBalanceAt { fork := fork, state := state } position +
        pendingAmount ((state.pendingDeposits electra).data.toList.filter fun deposit =>
          depositRegistryKey fork deposit.pubkey == requestPubkey { bytes := pqKey pqData }) := by
  obtain ⟨pass, rfl⟩ := processPendingDeposits_applied processed
  have queue : pass.result.pendingDeposits electra = pass.pending := rfl
  rw [queue, pendingAmount_filter_split pass]
  change actualBalanceAt { fork := fork, state := pass.next } position + _ = _
  rw [foldlM_applyPendingDeposit_registeredKey (Nat.le_trans (by decide) electra) computed
    registrations inside registered kept pass.applies]
  omega

end EthLib.Consensus
