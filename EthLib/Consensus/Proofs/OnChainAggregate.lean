module

public import EthLib.Consensus.Proofs.HonestProposer
public import EthLib.Consensus.Proofs.HonestAggregateSignatures
import EthLib.Base.Proofs.Forall2
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.BeaconApi.Pool
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Cryptography.Proofs.Bls.AggregatePerm

/-!
# Proofs: from Electra, the on-chain aggregate of network aggregates passes their checks

A proposer joins network aggregates of one data into one attestation.

Each network aggregate names one committee, with one bit per member of it.

The committees differ, and no validator attests in two of the aggregates.

When each passes the indexed check or the committee check at a state, so does that attestation.

The source is the on-chain aggregate of the Electra honest validator guide.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-! ## The attesters of a block of bits -/

/-- The attesters of a committee whose bits sit as a block inside longer bits, from its offset.

The block has one bit per member, and the attesters are those of the block alone. -/
private theorem committeeAttesters_block {bits block : Array Bool} {before after : List Bool}
    {committee : Array ValidatorIndex} (split : bits.toList = before ++ block.toList ++ after)
    (sized : block.size = committee.size) :
    committeeAttesters bits before.length committee = committeeAttesters block 0 committee := by
  have lengths := congrArg List.length split
  simp only [Array.length_toList, List.length_append] at lengths
  -- Each bit of the block is the bit at its place in the longer bits.
  have read : ∀ seat < block.size,
      bits.getD (before.length + seat) false = block.getD seat false := by
    intro seat inside
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
      ← Array.getElem?_toList, split, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using inside)]
  unfold committeeAttesters
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  refine List.filterMap_congr fun ⟨member, seat⟩ inside => ?_
  have below : seat < committee.size := by
    have := (List.mem_zipIdx inside).2.1
    simpa using this
  simp only [Nat.zero_add, read seat (sized ▸ below)]

/-- From Electra, the attesters of committees whose bits sit as blocks one after the other.

Each committee is read at its index, and its block has one bit per member.

The attesters are then those of each block, read alone. -/
private theorem committeesAttestersOf_blocks {slot : Slot} {active : Array ValidatorIndex}
    {shuffled : Array UInt64}
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    {bits : Array Bool} (blocks : List (CommitteeIndex × Array Bool))
    (good : ∀ block ∈ blocks, ∃ committee, getBeaconCommittee state slot block.1 = .ok committee ∧
      block.2.size = committee.size)
    {before : List Bool} (split : bits.toList = before ++ blocks.flatMap (·.2.toList)) :
    ∃ attesters, committeesAttestersOf preset slot bits
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) active shuffled
        (blocks.map (·.1)) before.length = .ok attesters ∧
      ∀ index, index ∈ attesters ↔ ∃ block ∈ blocks, ∃ committee here,
        getBeaconCommittee state slot block.1 = .ok committee ∧
        committeeAttesters block.2 0 committee = .ok here ∧ index ∈ here := by
  induction blocks generalizing before with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons block rest ih =>
    obtain ⟨committee, committeeOk, sized⟩ := good block List.mem_cons_self
    rw [List.flatMap_cons, ← List.append_assoc] at split
    -- The block alone has one bit per member, so its attesters have a value.
    obtain ⟨here, hereOk⟩ := committeeAttesters_ok sized
    have inBits := committeeAttesters_block split sized
    obtain ⟨there, thereOk, others⟩ :=
      ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    have blockLength : block.2.toList.length = committee.size := by simp [sized]
    rw [List.length_append, blockLength] at thereOk
    refine ⟨here ++ there, ?_, fun index => ?_⟩
    · rw [List.map_cons, committeesAttestersOf_cons_of_attesterShuffle shuffleOk, committeeOk]
      simp only [bind, Except.bind, inBits, hereOk, thereOk, pure, Except.pure]
    · rw [List.mem_append, others]
      constructor
      · rintro (member | ⟨other, otherMember, rest⟩)
        · exact ⟨block, List.mem_cons_self, committee, here, committeeOk, hereOk, member⟩
        · exact ⟨other, List.mem_cons_of_mem _ otherMember, rest⟩
      · rintro ⟨other, otherMember, otherCommittee, otherHere, otherOk, otherHereOk, member⟩
        rcases List.mem_cons.mp otherMember with rfl | otherMember
        · rw [committeeOk, Except.ok.injEq] at otherOk
          subst otherOk
          rw [hereOk, Except.ok.injEq] at otherHereOk
          subst otherHereOk
          exact .inl member
        · exact .inr ⟨other, otherMember, otherCommittee, otherHere, otherOk, otherHereOk, member⟩

/-- From Electra, the attesters of an attestation that names one committee are those of its bits.

They are read from a shuffle of the epoch of its slot that has a value. -/
private theorem mem_getAttestingIndices_of_single (electra : .pectra ≤ fork)
    {attestation : Attestation preset fork} {index : CommitteeIndex} {active : Array ValidatorIndex}
    {shuffled : Array UInt64}
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) =
      .ok (active, shuffled))
    (named : getCommitteeIndices (attestation.committeeBits electra) = [index])
    {indices : List ValidatorIndex} (computed : getAttestingIndices state attestation = .ok indices)
    (validator : ValidatorIndex) :
    validator ∈ indices ↔ ∃ committee here,
      getBeaconCommittee state attestation.data.slot index = .ok committee ∧
      committeeAttesters attestation.aggregationBits.bits 0 committee = .ok here ∧
      validator ∈ here := by
  rw [getAttestingIndices_of_attesterShuffle shuffleOk] at computed
  unfold attestingIndicesOf at computed
  rw [dite_eq_left electra, named] at computed
  dsimp only at computed
  rw [committeesAttestersOf_cons_of_attesterShuffle shuffleOk] at computed
  obtain ⟨attesters, attestersOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨committee, committeeOk, attestersOk⟩ := bind_ok_iff.mp attestersOk
  obtain ⟨here, hereOk, attestersOk⟩ := bind_ok_iff.mp attestersOk
  simp only [committeesAttestersOf, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
    List.append_nil] at attestersOk
  subst attestersOk
  rw [mem_sortedSet]
  constructor
  · intro member
    exact ⟨committee, here, committeeOk, hereOk, member⟩
  · rintro ⟨committee', here', committeeOk', hereOk', member⟩
    rw [committeeOk, Except.ok.injEq] at committeeOk'
    subst committeeOk'
    rw [hereOk, Except.ok.injEq] at hereOk'
    subst hereOk'
    exact member

/-! ## The committees of the on-chain aggregate -/

/-- From Electra, the committees of an on-chain aggregate are those of its sorted aggregates.

Each network aggregate names one committee, and their committees differ.

Each sorted aggregate then names its key alone, and the aggregate names the keys in order. -/
private theorem committees_of_ordered {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)} {attestation : Attestation preset fork}
    {ordered : List (CommitteeIndex × Attestation preset fork)}
    -- Each network aggregate names one committee.
    (one : ∀ aggregate ∈ networkAggregates,
      ∃ index, getCommitteeIndices (aggregate.committeeBits electra) = [index])
    -- Their committees differ.
    (distinct :
      (networkAggregates.flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation))
    -- The sorted aggregates of `computeOnChainAggregate_spec`, with their keys.
    (permuted : (ordered.map (·.2)).Perm networkAggregates)
    (sorted : ordered.Pairwise (fun a b => a.1 ≤ b.1))
    (heads : ∀ keyed ∈ ordered,
      (getCommitteeIndices (keyed.2.committeeBits electra)).head? = some keyed.1) :
    (∀ keyed ∈ ordered, getCommitteeIndices (keyed.2.committeeBits electra) = [keyed.1]) ∧
      getCommitteeIndices (attestation.committeeBits electra) = ordered.map (·.1) := by
  have inNetwork : ∀ keyed ∈ ordered, keyed.2 ∈ networkAggregates :=
    fun keyed member => permuted.mem_iff.mp (List.mem_map_of_mem member)
  have named : ∀ keyed ∈ ordered,
      getCommitteeIndices (keyed.2.committeeBits electra) = [keyed.1] := by
    intro keyed member
    obtain ⟨index, single⟩ := one keyed.2 (inNetwork keyed member)
    have head := heads keyed member
    rw [single, List.head?_cons, Option.some.injEq] at head
    rw [single, head]
  -- The committees of the aggregates increase strictly.
  have flat : ordered.flatMap (fun keyed => getCommitteeIndices (keyed.2.committeeBits electra)) =
      ordered.map (·.1) :=
    (List.flatMap_congr named).trans (List.flatMap_pure_eq_map Prod.fst ordered)
  have keysNodup : (ordered.map (·.1)).Nodup := by
    have reordered : (ordered.map (·.2)).flatMap (fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)) =
        ordered.flatMap fun keyed => getCommitteeIndices (keyed.2.committeeBits electra) := by
      simp [List.flatMap_map]
    rw [← flat, ← reordered]
    exact (permuted.flatMap_right _).nodup_iff.mpr distinct
  have increasing : (ordered.map (·.1)).Pairwise (· < ·) :=
    ((List.pairwise_map.mpr sorted).and keysNodup).imp fun ⟨le, ne⟩ => UInt64.lt_of_le_of_ne le ne
  -- The committee bits mark exactly those committees, so they name them in order.
  refine ⟨named, List.Pairwise.eq_of_mem_iff (getCommitteeIndices_sorted _
    (Nat.le_of_lt (UInt64.toNat_lt _))) increasing fun index => ?_⟩
  rw [BeaconApi.mem_getCommitteeIndices_iff (Nat.le_of_lt (UInt64.toNat_lt _)), List.mem_map]
  constructor
  · rintro ⟨below, set⟩
    obtain ⟨aggregate, member, head⟩ :=
      (committeeBits_computeOnChainAggregate joined ⟨index.toNat, below⟩).mp set
    obtain ⟨keyed, keyedMember, rfl⟩ := List.mem_map.mp (permuted.mem_iff.mpr member)
    rw [named keyed keyedMember, List.head?_cons, Option.some.injEq] at head
    exact ⟨keyed, keyedMember, by simpa using head⟩
  · rintro ⟨keyed, keyedMember, rfl⟩
    have below := lt_of_mem_getCommitteeIndices
      ((named keyed keyedMember) ▸ List.mem_singleton_self keyed.1)
    refine ⟨below, (committeeBits_computeOnChainAggregate joined ⟨keyed.1.toNat, below⟩).mpr
      ⟨keyed.2, inNetwork keyed keyedMember, ?_⟩⟩
    rw [named keyed keyedMember]
    simp

/-! ## The on-chain aggregate -/

/-- From Electra, the on-chain aggregate of network aggregates passes the indexed check.

The check is the indexed check with the BLS checks, at one state for all of them.

The network aggregates share one data.

Each names one committee, with one bit per member, and passes the check.

Their committees differ, and no validator attests in two of them. -/
theorem isValidIndexedAttestation_of_computeOnChainAggregate {config : Config}
    {electra : .pectra ≤ fork} {networkAggregates : List (Attestation preset fork)}
    {signers : List (List ValidatorIndex)} {data : AttestationData}
    {attestation : Attestation preset fork}
    -- The network aggregates share one data.
    (sameData : ∀ aggregate ∈ networkAggregates, aggregate.data = data)
    -- Each network aggregate names one committee, with one bit per member, at this state.
    (single : ∀ aggregate ∈ networkAggregates, ∃ index committee,
      getCommitteeIndices (aggregate.committeeBits electra) = [index] ∧
      getBeaconCommittee state data.slot index = .ok committee ∧
      aggregate.aggregationBits.bits.size = committee.size)
    -- Their committees differ.
    (distinct :
      (networkAggregates.flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- Each passes the indexed check at the state.
    (valid : ∀ aggregate ∈ networkAggregates, ∃ indexed,
      getIndexedAttestation state aggregate = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true)
    -- The attesters of each, at the state.
    (attesters : List.Forall₂ (fun aggregate indices =>
      getAttestingIndices state aggregate = .ok indices) networkAggregates signers)
    -- No validator attests in two of them.
    (disjoint : signers.flatten.Nodup)
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation)) :
    ∃ indexed, getIndexedAttestation state attestation = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true := by
  classical
  -- The attesters and the registered key of each validator, read from the state.
  let indicesOf : Attestation preset fork → List ValidatorIndex := fun aggregate =>
    match getAttestingIndices state aggregate with
    | .ok indices => indices
    | .error _ => []
  let pubkeyOf : ValidatorIndex → BLSPubkey := fun index =>
    match getValidator state index with
    | .ok validator => validator.pubkey
    | .error _ => default
  have indicesOfEq : ∀ {aggregate indices}, getAttestingIndices state aggregate = .ok indices →
      indicesOf aggregate = indices := fun computed => by simp only [indicesOf, computed]
  have signersEq : signers = networkAggregates.map indicesOf :=
    (map_eq_of_forall₂ (List.Forall₂.flip
      (attesters.imp fun _ _ computed => indicesOfEq computed))).symm
  -- The facts of each network aggregate: its attesters, their keys, and its signature.
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  have network : ∀ aggregate ∈ networkAggregates,
      getAttestingIndices state aggregate = .ok (indicesOf aggregate) ∧
      indicesOf aggregate ≠ [] ∧
      (∀ index ∈ indicesOf aggregate, ∃ validator,
        getValidator state index = .ok validator ∧ validator.pubkey = pubkeyOf index) ∧
      Signatures.fastAggregateVerify ((indicesOf aggregate).map pubkeyOf).toArray
        (Base.packBytes root) aggregate.signature = true := by
    intro aggregate member
    obtain ⟨indexed, indexedOk, checked⟩ := valid aggregate member
    obtain ⟨indices, pubkeys, domain', root', computed, nonempty, keyed, domained', rooted',
      verifies⟩ := fastAggregateVerify_of_isValidIndexedAttestation indexedOk checked
    rw [sameData aggregate member, domained, Except.ok.injEq] at domained'
    subst domained'
    rw [sameData aggregate member, rooted, Except.ok.injEq] at rooted'
    subst rooted'
    rw [indicesOfEq computed]
    -- The keys that the check reads are the registered keys of the attesters.
    have keysEq : pubkeys = indices.map pubkeyOf :=
      (map_eq_of_forall₂ (List.Forall₂.flip (keyed.imp fun _ _ ⟨validator, found, owned⟩ => by
        simp only [flip, pubkeyOf, found, owned]))).symm
    refine ⟨computed, nonempty, fun index inside => ?_, keysEq ▸ verifies⟩
    obtain ⟨pubkey, -, validator, found, -⟩ := exists_mem_of_forall₂ keyed inside
    exact ⟨validator, found, by simp only [pubkeyOf, found]⟩
  -- The proposer sorts the aggregates by their committee.
  obtain ⟨ordered, permuted, sorted, heads, bitsEq, signedEq, apart, first, firstHead, firstData⟩ :=
    computeOnChainAggregate_spec joined
  have inNetwork : ∀ keyed ∈ ordered, keyed.2 ∈ networkAggregates :=
    fun keyed member => permuted.mem_iff.mp (List.mem_map_of_mem member)
  -- Each sorted aggregate names its key alone, and the aggregate names the keys in order.
  obtain ⟨named, committeesEq⟩ := committees_of_ordered
    (fun aggregate member => by
      obtain ⟨index, -, one, -, -⟩ := single aggregate member
      exact ⟨index, one⟩)
    distinct joined permuted sorted heads
  have firstMember : first ∈ ordered := List.mem_of_head? firstHead
  have attestationData : attestation.data = data :=
    firstData.trans (sameData first.2 (inNetwork first firstMember))
  -- The shuffle of the epoch of the slot has a value, since a committee is read from it.
  obtain ⟨index, committee, -, committeeOk, -⟩ := single first.2 (inNetwork first firstMember)
  obtain ⟨active, shuffled, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk
  -- The bits of the aggregate are the blocks of the network aggregates, in their order.
  have split : attestation.aggregationBits.bits.toList =
      [] ++ (ordered.map fun keyed => (keyed.1, keyed.2.aggregationBits.bits)).flatMap
        (·.2.toList) := by
    rw [bitsEq, foldl_append_toList]
    simp [List.flatMap_map]
  obtain ⟨found, foundOk, foundMembers⟩ := committeesAttestersOf_blocks shuffleOk _
    (fun block member => by
      obtain ⟨keyed, keyedMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨index, committee, one, committeeOk, sized⟩ :=
        single keyed.2 (inNetwork keyed keyedMember)
      rw [named keyed keyedMember, List.cons.injEq] at one
      exact ⟨committee, one.1 ▸ committeeOk, sized⟩) split
  rw [List.map_map] at foundOk
  have computed : getAttestingIndices state attestation = .ok (sortedSet found) := by
    rw [getAttestingIndices_of_attesterShuffle (attestationData ▸ shuffleOk)]
    unfold attestingIndicesOf
    rw [dite_eq_left electra, committeesEq, attestationData]
    simp only [List.length_nil] at foundOk
    simp only [Function.comp_def] at foundOk
    simp only [foundOk, bind, Except.bind, pure, Except.pure]
  -- Its attesters are those of the network aggregates.
  have members : ∀ validator, validator ∈ sortedSet found ↔
      validator ∈ ordered.flatMap fun keyed => indicesOf keyed.2 := by
    intro validator
    rw [mem_sortedSet, foundMembers, List.mem_flatMap]
    constructor
    · rintro ⟨block, blockMember, rest⟩
      obtain ⟨keyed, keyedMember, rfl⟩ := List.mem_map.mp blockMember
      have one := named keyed keyedMember
      refine ⟨keyed, keyedMember, (mem_getAttestingIndices_of_single electra
        ((sameData keyed.2 (inNetwork keyed keyedMember)).symm ▸ shuffleOk) one
        (network keyed.2 (inNetwork keyed keyedMember)).1 validator).mpr ?_⟩
      rwa [sameData keyed.2 (inNetwork keyed keyedMember)]
    · rintro ⟨keyed, keyedMember, inside⟩
      have one := named keyed keyedMember
      have := (mem_getAttestingIndices_of_single electra
        ((sameData keyed.2 (inNetwork keyed keyedMember)).symm ▸ shuffleOk) one
        (network keyed.2 (inNetwork keyed keyedMember)).1 validator).mp inside
      rw [sameData keyed.2 (inNetwork keyed keyedMember)] at this
      exact ⟨(keyed.1, keyed.2.aggregationBits.bits), List.mem_map_of_mem keyedMember, this⟩
  -- Both lists hold each validator once, so the one permutes the other.
  have flatSigners : (ordered.flatMap fun keyed => indicesOf keyed.2).Perm signers.flatten := by
    have reordered : (ordered.map (·.2)).flatMap indicesOf =
        ordered.flatMap fun keyed => indicesOf keyed.2 := by
      simp [List.flatMap_map]
    rw [signersEq, ← reordered, ← List.flatMap_def]
    exact permuted.flatMap_right _
  have reordered : (sortedSet found).Perm (ordered.flatMap fun keyed => indicesOf keyed.2) :=
    (List.perm_ext_iff_of_nodup ((sortedSet_sorted found).imp UInt64.ne_of_lt)
      (flatSigners.nodup_iff.mpr disjoint)).mpr members
  -- The signature verifies under the keys of all the attesters, in the order of the aggregates.
  have verified : List.Forall₂ (fun keys signature =>
        Signatures.fastAggregateVerify keys.toArray (Base.packBytes root) signature = true)
      (ordered.map fun keyed => (indicesOf keyed.2).map pubkeyOf)
      (ordered.map fun keyed => keyed.2.signature) := by
    refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun keyed member => ?_))
    exact (network keyed.2 (inNetwork keyed member)).2.2.2
  have verifies := Signatures.fastAggregateVerify_aggregate_of_verified verified signedEq apart
  have keysFlat : (ordered.map fun keyed => (indicesOf keyed.2).map pubkeyOf).flatten =
      (ordered.flatMap fun keyed => indicesOf keyed.2).map pubkeyOf := by
    simp [List.flatMap_def, Function.comp_def]
  rw [keysFlat] at verifies
  refine isValidIndexedAttestation_of_fastAggregateVerify_pubkeys computed attestationData
    reordered ?_ (fun validator inside => ?_) domained rooted verifies
  · -- The first network aggregate has an attester.
    intro empty
    have nothing := List.flatMap_eq_nil_iff.mp empty first firstMember
    exact (network first.2 (inNetwork first firstMember)).2.1 nothing
  · obtain ⟨keyed, keyedMember, inside⟩ := List.mem_flatMap.mp inside
    exact (network keyed.2 (inNetwork keyed keyedMember)).2.2.1 validator inside

/-- From Electra, network aggregates of distinct committees of one slot share no attester.

It gives the `disjoint` premise of `isValidIndexedAttestation_of_computeOnChainAggregate`. -/
theorem nodup_flatten_of_distinct_committees {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)} {signers : List (List ValidatorIndex)}
    {data : AttestationData}
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The active validators of the epoch of the slot, times its committees, fit in 64 bits.
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset data.slot)).length *
      ((getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The network aggregates share one data.
    (sameData : ∀ aggregate ∈ networkAggregates, aggregate.data = data)
    -- Each committee that one of them names is below the count of committees of the slot.
    --
    -- `lt_getCommitteeCountPerSlot_of_checkAttestationCommittees` gives it from the check.
    --
    -- That bound reads the epoch of the target, which must be the epoch of the slot.
    (below : ∀ aggregate ∈ networkAggregates,
      ∀ index ∈ getCommitteeIndices (aggregate.committeeBits electra),
        index < getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot))
    -- Their committees differ.
    (distinct :
      (networkAggregates.flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- The attesters of each, at the state.
    (attesters : List.Forall₂ (fun aggregate indices =>
      getAttestingIndices state aggregate = .ok indices) networkAggregates signers) :
    signers.flatten.Nodup := by
  induction attesters with
  | nil => exact List.nodup_nil
  | @cons aggregate indices aggregates rest computed tail ih =>
    rw [List.flatMap_cons, List.nodup_append] at distinct
    rw [List.flatten_cons, List.nodup_append]
    refine ⟨(getAttestingIndices_sorted computed).imp UInt64.ne_of_lt,
      ih (fun other member => sameData other (List.mem_cons_of_mem _ member))
        (fun other member => below other (List.mem_cons_of_mem _ member)) distinct.2.1, ?_⟩
    intro validator here validator' there same
    subst same
    -- The validator is in a committee that each of the two aggregates names.
    obtain ⟨others, othersMember, there⟩ := List.mem_flatten.mp there
    obtain ⟨other, otherMember, otherComputed⟩ := exists_mem_of_forall₂ tail.flip othersMember
    obtain ⟨index, committee, named, committeeOk, inCommittee⟩ :=
      exists_mem_getBeaconCommittee_of_getAttestingIndices computed here
    obtain ⟨index', committee', named', committeeOk', inCommittee'⟩ :=
      exists_mem_getBeaconCommittee_of_getAttestingIndices otherComputed there
    rw [dite_eq_left electra] at named named'
    rw [sameData aggregate List.mem_cons_self] at committeeOk
    rw [sameData other (List.mem_cons_of_mem _ otherMember)] at committeeOk'
    -- Two committees of one slot that share a member are one committee.
    have same := (eq_of_mem_getBeaconCommittee within rfl
      (below aggregate List.mem_cons_self index named)
      (below other (List.mem_cons_of_mem _ otherMember) index' named') fits committeeOk
      committeeOk' inCommittee inCommittee').2
    subst same
    exact distinct.2.2 index named index (List.mem_flatMap.mpr ⟨other, otherMember, named'⟩) rfl

/-- From Electra, committees whose bits sit as blocks one after the other each pass.

Each block, read alone with its one committee, passes the walk with its own size.

The walk over all the committees then reaches the size of the bits. -/
private theorem attestationCommitteesSize_blocks {data : AttestationData} {bits : Array Bool}
    (blocks : List (CommitteeIndex × Array Bool))
    (good : ∀ block ∈ blocks,
      attestationCommitteesSize state data block.2 [block.1] 0 = .ok block.2.size)
    {before : List Bool} (split : bits.toList = before ++ blocks.flatMap (·.2.toList)) :
    attestationCommitteesSize state data bits (blocks.map (·.1)) before.length =
      .ok bits.size := by
  induction blocks generalizing before with
  | nil =>
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.flatMap_nil, List.append_nil] at lengths
    rw [List.map_nil, attestationCommitteesSize_nil, lengths]
  | cons block rest ih =>
    have alone := good block List.mem_cons_self
    rw [attestationCommitteesSize_cons] at alone
    obtain ⟨count, countOk, alone⟩ := bind_ok_iff.mp alone
    obtain ⟨⟨⟩, belowOk, alone⟩ := bind_ok_iff.mp alone
    obtain ⟨committee, committeeOk, alone⟩ := bind_ok_iff.mp alone
    obtain ⟨here, hereOk, alone⟩ := bind_ok_iff.mp alone
    obtain ⟨⟨⟩, someOk, alone⟩ := bind_ok_iff.mp alone
    rw [attestationCommitteesSize_nil, Except.ok.injEq, Nat.zero_add] at alone
    rw [List.flatMap_cons, ← List.append_assoc] at split
    -- The block sits inside the bits, so its committee has the same attesters there.
    have inBits := committeeAttesters_block split alone.symm
    have rest' := ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    simp only [List.length_append, Array.length_toList, ← alone] at rest'
    rw [List.map_cons, attestationCommitteesSize_cons]
    simp only [bind, Except.bind] at countOk belowOk committeeOk hereOk someOk ⊢
    simp only [countOk, belowOk, committeeOk, inBits, hereOk, someOk, rest']

/-- From Electra, the on-chain aggregate of network aggregates passes the committee check.

With `isValidIndexedAttestation_of_computeOnChainAggregate`, it gives two premises of a theorem.

They are `committees` and `valid` of `processAttestation_exists_ok`, which needs `.altair ≤ fork`.
-/
theorem checkAttestationCommittees_of_computeOnChainAggregate {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)} {data : AttestationData}
    {attestation : Attestation preset fork}
    -- The network aggregates share one data.
    (sameData : ∀ aggregate ∈ networkAggregates, aggregate.data = data)
    -- Each network aggregate names one committee.
    (one : ∀ aggregate ∈ networkAggregates,
      ∃ index, getCommitteeIndices (aggregate.committeeBits electra) = [index])
    -- Their committees differ.
    (distinct :
      (networkAggregates.flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- Each passes the committee check at the state.
    (checked : ∀ aggregate ∈ networkAggregates,
      checkAttestationCommittees state aggregate = .ok ())
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation)) :
    checkAttestationCommittees state attestation = .ok () := by
  obtain ⟨ordered, permuted, sorted, heads, bitsEq, -, -, first, firstHead, firstData⟩ :=
    computeOnChainAggregate_spec joined
  have inNetwork : ∀ keyed ∈ ordered, keyed.2 ∈ networkAggregates :=
    fun keyed member => permuted.mem_iff.mp (List.mem_map_of_mem member)
  obtain ⟨named, committeesEq⟩ :=
    committees_of_ordered one distinct joined permuted sorted heads
  have firstMember : first ∈ ordered := List.mem_of_head? firstHead
  have attestationData : attestation.data = data :=
    firstData.trans (sameData first.2 (inNetwork first firstMember))
  -- Each sorted aggregate passes the index check of the data, and its own committee alone.
  have each : ∀ keyed ∈ ordered,
      (if .glamsterdam ≤ fork then data.index < 2 else data.index = 0) ∧
      attestationCommitteesSize state data keyed.2.aggregationBits.bits [keyed.1] 0 =
        .ok keyed.2.aggregationBits.bits.size := by
    intro keyed member
    have passed := checked keyed.2 (inNetwork keyed member)
    unfold checkAttestationCommittees at passed
    rw [dite_eq_left electra, named keyed member, sameData keyed.2 (inNetwork keyed member)]
      at passed
    -- The check is the index check, then the walk, then the length of the bits.
    cases sizeOk : attestationCommitteesSize state data keyed.2.aggregationBits.bits [keyed.1] 0
    all_goals by_cases gloas : Fork.glamsterdam ≤ fork
    all_goals by_cases two : data.index < 2
    all_goals by_cases zero : data.index = 0
    all_goals simp_all [ensure, bind, Except.bind]
  -- The bits of the aggregate are the blocks of the network aggregates, in their order.
  have split : attestation.aggregationBits.bits.toList =
      [] ++ (ordered.map fun keyed => (keyed.1, keyed.2.aggregationBits.bits)).flatMap
        (·.2.toList) := by
    rw [bitsEq, foldl_append_toList]
    simp [List.flatMap_map]
  have walked := attestationCommitteesSize_blocks _
    (fun block member => by
      obtain ⟨keyed, keyedMember, rfl⟩ := List.mem_map.mp member
      exact (each keyed keyedMember).2) split
  rw [List.map_map, List.length_nil] at walked
  unfold checkAttestationCommittees
  rw [dite_eq_left electra, committeesEq, attestationData]
  simp only [Function.comp_def] at walked
  -- The index check reads the shared data, and the walk reaches the length of the bits.
  have index := (each first firstMember).1
  by_cases gloas : Fork.glamsterdam ≤ fork
  all_goals simp_all [ensure, bind, Except.bind]

end EthLib.Consensus
