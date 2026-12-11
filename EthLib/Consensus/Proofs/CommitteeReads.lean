module

public import EthLib.Consensus.Accessors
public import EthLib.Consensus.AggregationCommittee
import EthLib.Base.Proofs.MapM

/-!
# Proofs: committee counts, slot members, indexed attestations and aggregator seeds

From PQ the count of committees in a slot follows a list of counts, when there is one.

Otherwise it follows the active validators, up to a maximum that the configuration sets.

The members of a slot are those of its committees, committee after committee.

An indexed attestation holds the given indices in their order, within a limit.

Aggregator number `k` of an aggregation committee is drawn with the seed of `k`.

[EIP-8530][eip-8530] specifies the aggregation committees, and lowers the most committees in a slot.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#aggregation-committees
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- From PQ, the count of committees in each slot of an epoch `e`, for `n` active validators.

With a list of `L` counts, it is the count at stage `floor(e / 8) mod L`.

With no list, it is `max(1, min(M, q))`, for the most committees `M` of the configuration.

Here `q` is `floor(floor(n / SLOTS_PER_EPOCH) / TARGET_COMMITTEE_SIZE)`. -/
theorem committeeCountOf_of_pq (pq : .pq ≤ fork) {config : Config} {epoch : Epoch}
    {active : UInt64} :
    committeeCountOf config preset fork epoch active =
      (config.X_COMMITTEE_COUNTS[(epoch / 8).toNat % config.X_COMMITTEE_COUNTS.length]?).getD
        (max 1 (min config.X_MAX_COMMITTEE_COUNT_PER_SLOT
          (active / preset.SLOTS_PER_EPOCH / preset.TARGET_COMMITTEE_SIZE))) := by
  unfold committeeCountOf
  cases config.X_COMMITTEE_COUNTS <;> simp [pq, Nat.mod_lt]

/-- Before PQ, the count of committees in each slot, for `n` active validators.

It is `max(1, min(MAX_COMMITTEES_PER_SLOT, q))`.

Here `q` is `floor(floor(n / SLOTS_PER_EPOCH) / TARGET_COMMITTEE_SIZE)`. -/
theorem committeeCountOf_of_lt_pq (before : fork < .pq) {config : Config} {epoch : Epoch}
    {active : UInt64} :
    committeeCountOf config preset fork epoch active =
      max 1 (min preset.MAX_COMMITTEES_PER_SLOT
        (active / preset.SLOTS_PER_EPOCH / preset.TARGET_COMMITTEE_SIZE)) := by
  have notPq : ¬.pq ≤ fork := Nat.not_le_of_lt before
  simp [committeeCountOf, notPq]

/-- Under the rules from PQ, the count of committees in each slot of an epoch of a state.

The state may be of any fork.

With a list of counts, it is the count of the stage of the epoch, whatever the state.

With no list, it follows the validators active in the epoch, up to the configured maximum. -/
theorem getCommitteeCountPerSlot_of_pq {rulesFork : Fork} (pq : .pq ≤ rulesFork)
    {config : Config} (state : BeaconState preset fork) (epoch : Epoch) :
    getCommitteeCountPerSlot config state epoch rulesFork =
      (config.X_COMMITTEE_COUNTS[(epoch / 8).toNat % config.X_COMMITTEE_COUNTS.length]?).getD
        (max 1 (min config.X_MAX_COMMITTEE_COUNT_PER_SLOT
          ((getActiveValidatorIndices state epoch).length.toUInt64 / preset.SLOTS_PER_EPOCH /
            preset.TARGET_COMMITTEE_SIZE))) :=
  committeeCountOf_of_pq pq

/-- Under the rules before PQ, the count of committees in each slot of an epoch of a state.

The state may be of any fork.

It follows the validators active in the epoch, up to the most committees of the preset. -/
theorem getCommitteeCountPerSlot_of_lt_pq {rulesFork : Fork} (before : rulesFork < .pq)
    {config : Config} (state : BeaconState preset fork) (epoch : Epoch) :
    getCommitteeCountPerSlot config state epoch rulesFork =
      max 1 (min preset.MAX_COMMITTEES_PER_SLOT
        ((getActiveValidatorIndices state epoch).length.toUInt64 / preset.SLOTS_PER_EPOCH /
          preset.TARGET_COMMITTEE_SIZE)) :=
  committeeCountOf_of_lt_pq before

/-- The members of the committees of a slot are computed exactly when each committee is.

They are then the members of each committee, committee after committee. -/
theorem slotCommitteeMembersOf_eq_ok_iff {slot : Slot} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} {members : Array ValidatorIndex} :
    slotCommitteeMembersOf preset slot perSlot active shuffled = .ok members ↔
      ∃ committees : List (Array ValidatorIndex),
        (List.range perSlot.toNat).mapM
            (fun index => beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled) =
          .ok committees ∧
        members.toList = (committees.map Array.toList).flatten := by
  unfold slotCommitteeMembersOf
  rw [foldlM_append_eq_flatten_mapM]
  cases (List.range perSlot.toNat).mapM
      (fun index => beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled) <;>
    simp [bind, Except.bind, pure, Except.pure, ← Array.toList_inj, eq_comm]

/-- An attestation with the given indices of its signers is computed exactly when:

- the indices fit the limit of the fork;
- and it then holds those indices in their order, the data and the signature of the attestation;
- and it holds the given proof. -/
theorem indexedAttestationOf_eq_ok_iff {attestation : Attestation preset fork}
    {indices : List ValidatorIndex} {proof : Since .pq fork (AttestationProof preset)}
    {indexed : IndexedAttestation preset fork} :
    indexedAttestationOf attestation indices proof = .ok indexed ↔
      indices.length ≤ maxAttesters preset fork ∧
        indexed.attestingIndices.data.toList = indices ∧ indexed.data = attestation.data ∧
        indexed.signature = attestation.signature ∧ indexed.proof = proof := by
  obtain ⟨⟨list, bound⟩, data, signature, given⟩ := indexed
  unfold indexedAttestationOf
  split <;> rename_i fits
  · simp [fits, pure, Except.pure, Serialization.Ssz.ForkList.ofSszList, ← Array.toList_inj,
      eq_comm]
  · simp [fits, throw, throwThe, MonadExceptOf.throw]

/-- An attestation with the given indices of its signers fails exactly when they pass the limit. -/
theorem indexedAttestationOf_eq_error_iff {attestation : Attestation preset fork}
    {indices : List ValidatorIndex} {proof : Since .pq fork (AttestationProof preset)}
    {error : AccessorError} :
    indexedAttestationOf attestation indices proof = .error error ↔
      maxAttesters preset fork < indices.length ∧
        error = .tooManyAttesters indices.length (maxAttesters preset fork) := by
  unfold indexedAttestationOf
  split <;> rename_i fits
  · simp [Nat.not_lt.mpr fits, pure, Except.pure]
  · simp [Nat.lt_of_not_le fits, throw, throwThe, MonadExceptOf.throw, eq_comm]

/-- A draw with candidates left picks aggregator number `k`, for `k` aggregators drawn so far.

The balance-weighted pick reads the seed of the aggregation committee and `k`.

The pick joins the aggregators, every copy of it leaves the candidates, and the draws go on. -/
theorem drawAggregators_succ_eq_ok_iff {state : BeaconState preset fork} {seed : Bytes32}
    {remaining : Nat} {drawn candidates result : Array ValidatorIndex}
    (nonempty : candidates.size ≠ 0) :
    drawAggregators state seed (remaining + 1) drawn candidates = .ok result ↔
      ∃ pick : Vector ValidatorIndex 1,
        computeBalanceWeightedSelection state candidates (aggregatorSeed seed drawn.size) 1
          false = .ok pick ∧
        drawAggregators state seed remaining (drawn.push pick[0])
          (candidates.filter (· != pick[0])) = .ok result := by
  simp only [drawAggregators, nonempty, ↓reduceIte]
  exact bind_ok_iff

end EthLib.Consensus
