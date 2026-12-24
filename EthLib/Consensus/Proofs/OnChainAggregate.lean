module

public import EthLib.Consensus.Proofs.HonestProposer
public import EthLib.Consensus.Proofs.HonestAggregateSignatures
public import EthLib.Consensus.Proofs.Gossip.Attestation
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.SigningContextKept
import Batteries.Data.UInt
import EthLib.Base.Proofs.Forall2
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.BeaconApi.Pool
import EthLib.Consensus.Proofs.DepositPubkey
import EthLib.Consensus.Proofs.Gossip.Pq
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.StarkContracts
import EthLib.Consensus.Proofs.Transition.StarkStatements
import EthLib.Cryptography.Proofs.Bls.AggregatePerm

/-!
# Proofs: from Electra, the on-chain aggregate of network aggregates passes their checks

A proposer joins network aggregates of one data into one attestation.

Each network aggregate names one committee, with one bit per member of it.

The committees differ; with bounds on the state, no validator attests in two of the aggregates.

When each passes the indexed check at a state, so does that attestation.

When each passes the committee check at a state, so does that attestation.

The step of a later state of the same fork accepts it, under sufficient conditions.

Gossip accepted the aggregates, runs keep committees and keys, and the data passes its checks there.

From PQ the step checks no signature; the merged proofs of the aggregates prove its statements.

The source is the on-chain aggregate of the Electra honest validator guide.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-! ## The attesters of a block of bits -/

/-- From Electra, reading the committees one by one gives the same attesters. -/
theorem getAttestingIndices_of_electra (electra : .pectra ≤ fork)
    {attestation : Attestation preset fork} :
    getAttestingIndices config state attestation = (do
      return sortedSet (← committeesAttesters config state fork attestation.data.slot
        attestation.aggregationBits.bits (getCommitteeIndices (attestation.committeeBits electra))
        0)) := by
  cases shuffleOk : attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) with
  | error _ =>
    unfold getAttestingIndices
    split
    · rename_i unnamed
      obtain ⟨_, empty⟩ := unnamed
      simp [empty, committeesAttesters, sortedSet, bind, Except.bind, pure, Except.pure]
    simp only [shuffleOk]
  | ok pair =>
    obtain ⟨active, shuffled⟩ := pair
    -- The shared shuffle gives the same committee at each index.
    have walk : ∀ (committees : List CommitteeIndex) (offset : Nat),
        committeesAttestersOf preset attestation.data.slot attestation.aggregationBits.bits
          (getCommitteeCountPerSlot config state
            (computeEpochAtSlot preset attestation.data.slot) fork)
          active shuffled committees offset =
        committeesAttesters config state fork attestation.data.slot
          attestation.aggregationBits.bits committees offset := by
      intro committees
      induction committees with
      | nil => intro offset; rfl
      | cons index rest ih =>
        intro offset
        simp only [committeesAttestersOf_cons_of_attesterShuffle shuffleOk, committeesAttesters,
          ih]
    rw [getAttestingIndices_of_attesterShuffle shuffleOk]
    simp only [attestingIndicesOf, dite_eq_left electra, walk]

/-- From Electra, the attesters of committees whose bits sit as blocks one after the other. -/
private theorem committeesAttesters_blocks {slot : Slot}
    -- Some bits, and blocks of bits, each with the index of its committee.
    {bits : Array Bool} (blocks : List (CommitteeIndex × Array Bool))
    -- Each committee is read at its index, and its block has one bit per member.
    (good : ∀ block ∈ blocks, ∃ committee,
      -- The committee of the block is read at its index.
      getBeaconCommittee config state slot block.1 = .ok committee ∧
      block.2.size = committee.size)
    -- The bits are some bits `before`, then the blocks one after the other.
    {before : List Bool} (split : bits.toList = before ++ blocks.flatMap (·.2.toList)) :
    -- The attesters of the committees, read from the end of `before`, have a value.
    ∃ attesters,
      committeesAttesters config state fork slot bits (blocks.map (·.1)) before.length =
        .ok attesters ∧
      -- A validator is an attester exactly when some block holds it among its own attesters.
      ∀ index, index ∈ attesters ↔ ∃ block ∈ blocks, ∃ committee here,
        getBeaconCommittee config state slot block.1 = .ok committee ∧
        -- The bits of the block alone, against that committee, give the attesters `here`.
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
    · rw [List.map_cons, committeesAttesters, committeeOk]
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

/-- From Electra, the attesters of an attestation that names one committee are those of its bits. -/
private theorem mem_getAttestingIndices_of_single
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {attestation : Attestation preset fork} {index : CommitteeIndex}
    -- The committee bits name the one committee at `index`.
    (named : getCommitteeIndices (attestation.committeeBits electra) = [index])
    (validator : ValidatorIndex) :
    -- The validator attests exactly when its bit is set in that committee.
    (∃ indices, getAttestingIndices config state attestation = .ok indices ∧ validator ∈ indices) ↔
      ∃ committee here,
        -- The committee at `index` of the slot is `committee`.
        getBeaconCommittee config state attestation.data.slot index = .ok committee ∧
        -- The aggregation bits, against that committee, give the attesters `here`.
        committeeAttesters attestation.aggregationBits.bits 0 committee = .ok here ∧
        -- The validator is among `here`.
        validator ∈ here := by
  simp only [getAttestingIndices_of_electra electra, named]
  constructor
  · rintro ⟨indices, computed, member⟩
    obtain ⟨attesters, attestersOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rw [committeesAttesters] at attestersOk
    obtain ⟨committee, committeeOk, attestersOk⟩ := bind_ok_iff.mp attestersOk
    obtain ⟨here, hereOk, attestersOk⟩ := bind_ok_iff.mp attestersOk
    simp only [committeesAttesters, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      List.append_nil] at attestersOk
    subst attestersOk
    exact ⟨committee, here, committeeOk, hereOk, mem_sortedSet.mp member⟩
  · rintro ⟨committee, here, committeeOk, hereOk, member⟩
    refine ⟨sortedSet here, ?_, mem_sortedSet.mpr member⟩
    simp [committeesAttesters, committeeOk, hereOk, bind, Except.bind, pure, Except.pure]

/-! ## The committees of the on-chain aggregate -/

/-- From Electra, the committees of an on-chain aggregate are those of its sorted aggregates. -/
private theorem committees_of_ordered
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)} {attestation : Attestation preset fork}
    {ordered : List (CommitteeIndex × Attestation preset fork)}
    -- Each network aggregate names one committee.
    (one : ∀ aggregate ∈ networkAggregates,
      ∃ index, getCommitteeIndices (aggregate.committeeBits electra) = [index])
    -- Their committees differ.
    (distinct :
      (networkAggregates.flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- The network aggregates join into the on-chain aggregate `attestation`.
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation))
    -- The aggregates of `ordered` are the network aggregates, in some order.
    (permuted : (ordered.map (·.2)).Perm networkAggregates)
    -- The entries of `ordered` are sorted by their committee index.
    (sorted : ordered.Pairwise (fun a b => a.1 ≤ b.1))
    -- The first committee of each aggregate of `ordered` is the index of its entry.
    (heads : ∀ keyed ∈ ordered,
      (getCommitteeIndices (keyed.2.committeeBits electra)).head? = some keyed.1) :
    -- Each aggregate of `ordered` names the committee of its entry alone.
    (∀ keyed ∈ ordered, getCommitteeIndices (keyed.2.committeeBits electra) = [keyed.1]) ∧
      -- The committees of the entries increase strictly.
      (ordered.map (·.1)).Pairwise (· < ·) ∧
      -- The on-chain aggregate names the committees of the entries, in order.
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
  refine ⟨named, increasing, List.Pairwise.eq_of_mem_iff (getCommitteeIndices_sorted _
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

/-- From Electra, joining network aggregates preserves exactly their attesters. -/
theorem mem_getAttestingIndices_computeOnChainAggregate
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {networkAggregates : List (Attestation preset fork)}
    {data : AttestationData}
    {attestation : Attestation preset fork}
    -- The network aggregates share one data.
    (sameData : ∀ aggregate ∈ networkAggregates, aggregate.data = data)
    -- Each network aggregate names one committee, with one bit per member, at this state.
    (single : ∀ aggregate ∈ networkAggregates, ∃ index committee,
      getCommitteeIndices (aggregate.committeeBits electra) = [index] ∧
      getBeaconCommittee config state data.slot index = .ok committee ∧
      aggregate.aggregationBits.bits.size = committee.size)
    -- Their committees differ.
    (distinct :
      (networkAggregates.flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- The network aggregates join into the on-chain aggregate `attestation`.
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation)) :
    -- The attesters of the on-chain aggregate are `indices`.
    ∃ indices, getAttestingIndices config state attestation = .ok indices ∧
      -- A validator is among them exactly when it attests in some network aggregate.
      ∀ validator, validator ∈ indices ↔ ∃ aggregate ∈ networkAggregates, ∃ signers,
        getAttestingIndices config state aggregate = .ok signers ∧ validator ∈ signers := by
  -- The proposer sorts the aggregates by their committee.
  obtain ⟨ordered, permuted, sorted, heads, bitsEq, -⟩ :=
    computeOnChainAggregate_spec joined
  have inNetwork : ∀ keyed ∈ ordered, keyed.2 ∈ networkAggregates :=
    fun keyed member => permuted.mem_iff.mp (List.mem_map_of_mem member)
  -- Each sorted aggregate names its key alone, and the aggregate names the keys in order.
  obtain ⟨named, -, committeesEq⟩ := committees_of_ordered
    (fun aggregate member => by
      obtain ⟨index, -, one, -, -⟩ := single aggregate member
      exact ⟨index, one⟩)
    distinct joined permuted sorted heads
  have attestationData := computeOnChainAggregate_data sameData joined
  -- The bits of the aggregate are the blocks of the network aggregates, in their order.
  have split : attestation.aggregationBits.bits.toList =
      [] ++ (ordered.map fun keyed => (keyed.1, keyed.2.aggregationBits.bits)).flatMap
        (·.2.toList) := by
    rw [bitsEq, foldl_append_toList]
    simp [List.flatMap_map]
  obtain ⟨found, foundOk, foundMembers⟩ :=
    committeesAttesters_blocks (state := state) (slot := data.slot) _
      (fun block member => by
        obtain ⟨keyed, keyedMember, rfl⟩ := List.mem_map.mp member
        obtain ⟨index, committee, one, committeeOk, sized⟩ :=
          single keyed.2 (inNetwork keyed keyedMember)
        rw [named keyed keyedMember, List.cons.injEq] at one
        exact ⟨committee, one.1 ▸ committeeOk, sized⟩) split
  rw [List.map_map] at foundOk
  have computed : getAttestingIndices config state attestation = .ok (sortedSet found) := by
    rw [getAttestingIndices_of_electra electra, committeesEq, attestationData]
    simp only [List.length_nil, Function.comp_def] at foundOk
    simp only [foundOk, bind, Except.bind, pure, Except.pure]
  refine ⟨_, computed, fun validator => ?_⟩
  rw [mem_sortedSet, foundMembers]
  constructor
  · rintro ⟨block, blockMember, rest⟩
    obtain ⟨keyed, keyedMember, rfl⟩ := List.mem_map.mp blockMember
    refine ⟨keyed.2, inNetwork keyed keyedMember,
      (mem_getAttestingIndices_of_single electra (named keyed keyedMember) validator).mpr ?_⟩
    rwa [sameData keyed.2 (inNetwork keyed keyedMember)]
  · rintro ⟨aggregate, member, inside⟩
    obtain ⟨keyed, keyedMember, rfl⟩ := List.mem_map.mp (permuted.mem_iff.mpr member)
    have here := (mem_getAttestingIndices_of_single electra (named keyed keyedMember)
      validator).mp inside
    rw [sameData keyed.2 (inNetwork keyed keyedMember)] at here
    exact ⟨(keyed.1, keyed.2.aggregationBits.bits), List.mem_map_of_mem keyedMember, here⟩

/-- From Electra, the on-chain aggregate of network aggregates passes the indexed check.

The check is the indexed check with the BLS checks, at one state for all of them.

The network aggregates share one data.

Each names one committee, with one bit per member, and passes the check.

Their committees differ, and no validator attests in two of them.

The fork is before PQ, where the aggregate carries a BLS signature. -/
theorem isValidIndexedAttestation_of_computeOnChainAggregate {config : Config}
    {electra : .pectra ≤ fork} (before : fork < .pq)
    -- The fork is Electra or later.
    {networkAggregates : List (Attestation preset fork)}
    {signers : List (List ValidatorIndex)} {data : AttestationData}
    {attestation : Attestation preset fork}
    -- The network aggregates share one data.
    (sameData : ∀ aggregate ∈ networkAggregates, aggregate.data = data)
    -- Each network aggregate names one committee, with one bit per member, at this state.
    (single : ∀ aggregate ∈ networkAggregates, ∃ index committee,
      getCommitteeIndices (aggregate.committeeBits electra) = [index] ∧
      getBeaconCommittee config state data.slot index = .ok committee ∧
      aggregate.aggregationBits.bits.size = committee.size)
    -- Their committees differ.
    (distinct :
      (networkAggregates.flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- Each passes the indexed check with the BLS checks at the state.
    (valid : ∀ aggregate ∈ networkAggregates, ∃ indexed,
      getIndexedAttestation config state aggregate (.absent before) = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true)
    -- The attesters of each, at the state.
    (attesters : List.Forall₂ (fun aggregate indices =>
      getAttestingIndices config state aggregate = .ok indices) networkAggregates signers)
    -- No validator attests in two of them.
    (disjoint : signers.flatten.Nodup)
    -- The network aggregates join into the on-chain aggregate `attestation`.
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation)) :
    -- The on-chain aggregate has an indexed form `indexed` at the state.
    ∃ indexed, getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
      -- That indexed form passes the indexed check with the BLS checks at the state.
      isValidIndexedAttestation config .bls state indexed = .ok true := by
  classical
  -- The attesters and the registered key of each validator, read from the state.
  let indicesOf : Attestation preset fork → List ValidatorIndex := fun aggregate =>
    match getAttestingIndices config state aggregate with
    | .ok indices => indices
    | .error _ => []
  let pubkeyOf : ValidatorIndex → BLSPubkey := fun index =>
    match getValidator state index with
    | .ok validator => validator.pubkey
    | .error _ => default
  have indicesOfEq : ∀ {aggregate indices},
      getAttestingIndices config state aggregate = .ok indices →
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
      getAttestingIndices config state aggregate = .ok (indicesOf aggregate) ∧
      indicesOf aggregate ≠ [] ∧
      (∀ index ∈ indicesOf aggregate, ∃ validator,
        getValidator state index = .ok validator ∧ validator.pubkey = pubkeyOf index) ∧
      Signatures.fastAggregateVerify ((indicesOf aggregate).map pubkeyOf).toArray
        (Base.bytesOfVector root) (aggregate.signature before) = true := by
    intro aggregate member
    obtain ⟨indexed, indexedOk, checked⟩ := valid aggregate member
    obtain ⟨indices, pubkeys, domain', root', computed, nonempty, keyed, domained', rooted',
      verifies⟩ := fastAggregateVerify_of_isValidIndexedAttestation before indexedOk checked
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
  obtain ⟨found, computed, members⟩ :=
    mem_getAttestingIndices_computeOnChainAggregate sameData single distinct joined
  -- The proposer sorts the aggregates by their committee.
  obtain ⟨ordered, permuted, -, -, -, signed, first, firstHead, firstData⟩ :=
    computeOnChainAggregate_spec joined
  obtain ⟨signedEq, apart⟩ := signed before
  have inNetwork : ∀ keyed ∈ ordered, keyed.2 ∈ networkAggregates :=
    fun keyed member => permuted.mem_iff.mp (List.mem_map_of_mem member)
  have firstMember : first ∈ ordered := List.mem_of_head? firstHead
  have attestationData : attestation.data = data :=
    firstData.trans (sameData first.2 (inNetwork first firstMember))
  -- Both lists hold each validator once, so the one permutes the other.
  have flatSigners : (ordered.flatMap fun keyed => indicesOf keyed.2).Perm signers.flatten := by
    have reordered : (ordered.map (·.2)).flatMap indicesOf =
        ordered.flatMap fun keyed => indicesOf keyed.2 := by
      simp [List.flatMap_map]
    rw [signersEq, ← reordered, ← List.flatMap_def]
    exact permuted.flatMap_right _
  have reordered : found.Perm (ordered.flatMap fun keyed => indicesOf keyed.2) := by
    refine (List.perm_ext_iff_of_nodup ((getAttestingIndices_sorted computed).imp UInt64.ne_of_lt)
      (flatSigners.nodup_iff.mpr disjoint)).mpr fun validator => ?_
    rw [members, List.mem_flatMap]
    constructor
    · rintro ⟨aggregate, member, signers, read, inside⟩
      obtain ⟨keyed, keyedMember, rfl⟩ := List.mem_map.mp (permuted.mem_iff.mpr member)
      exact ⟨keyed, keyedMember, (indicesOfEq read).symm ▸ inside⟩
    · rintro ⟨keyed, keyedMember, inside⟩
      have member := inNetwork keyed keyedMember
      exact ⟨_, member, _, (network _ member).1, inside⟩
  -- The signature verifies under the keys of all the attesters, in the order of the aggregates.
  have verified : List.Forall₂ (fun keys signature =>
        Signatures.fastAggregateVerify keys.toArray (Base.bytesOfVector root) signature = true)
      (ordered.map fun keyed => (indicesOf keyed.2).map pubkeyOf)
      (ordered.map fun keyed => keyed.2.signature before) := by
    refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun keyed member => ?_))
    exact (network keyed.2 (inNetwork keyed member)).2.2.2
  have verifies := Signatures.fastAggregateVerify_aggregate_of_verified verified signedEq apart
  have keysFlat : (ordered.map fun keyed => (indicesOf keyed.2).map pubkeyOf).flatten =
      (ordered.flatMap fun keyed => indicesOf keyed.2).map pubkeyOf := by
    simp [List.flatMap_def, Function.comp_def]
  rw [keysFlat] at verifies
  refine isValidIndexedAttestation_of_fastAggregateVerify_pubkeys before computed attestationData
    reordered ?_ (fun validator inside => ?_) domained rooted verifies
  · -- The first network aggregate has an attester.
    intro empty
    have nothing := List.flatMap_eq_nil_iff.mp empty first firstMember
    exact (network first.2 (inNetwork first firstMember)).2.1 nothing
  · obtain ⟨keyed, keyedMember, inside⟩ := List.mem_flatMap.mp inside
    exact (network keyed.2 (inNetwork keyed keyedMember)).2.2.1 validator inside

/-- From Electra, network aggregates of one data and distinct committees share no attester. -/
theorem nodup_flatten_of_distinct_committees
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {networkAggregates : List (Attestation preset fork)} {signers : List (List ValidatorIndex)}
    {data : AttestationData}
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The active validators of the epoch of the slot, times its committees, fit in 64 bits.
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset data.slot)).length *
      ((getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The network aggregates share one data.
    (sameData : ∀ aggregate ∈ networkAggregates, aggregate.data = data)
    -- The target is the epoch of the slot, as the attestation step checks.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Each passes the committee check at the state.
    (checked : ∀ aggregate ∈ networkAggregates,
      checkAttestationCommittees config state aggregate = .ok ())
    -- Their committees differ.
    (distinct :
      (networkAggregates.flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- The attesters of each, at the state.
    (attesters : List.Forall₂ (fun aggregate indices =>
      getAttestingIndices config state aggregate = .ok indices) networkAggregates signers) :
    -- No validator attests in two of them, as the indexed check of the joined aggregate needs.
    signers.flatten.Nodup := by
  -- Each committee that one of them names is below the count of committees of the slot.
  have below : ∀ aggregate ∈ networkAggregates,
      ∀ index ∈ getCommitteeIndices (aggregate.committeeBits electra),
        index < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) := by
    intro aggregate member index named
    have bound := lt_getCommitteeCountPerSlot_of_checkAttestationCommittees
      (checked aggregate member) (index := index) (by rw [dite_eq_left electra]; exact named)
    rwa [sameData aggregate member, slotEpoch] at bound
  clear checked
  induction attesters with
  | nil => exact List.nodup_nil
  | @cons aggregate indices aggregates rest computed tail ih =>
    rw [List.flatMap_cons, List.nodup_append] at distinct
    rw [List.flatten_cons, List.nodup_append]
    refine ⟨(getAttestingIndices_sorted computed).imp UInt64.ne_of_lt,
      ih (fun other member => sameData other (List.mem_cons_of_mem _ member)) distinct.2.1
        (fun other member => below other (List.mem_cons_of_mem _ member)), ?_⟩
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

/-- From Electra, the on-chain aggregate of network aggregates passes the committee check. -/
theorem checkAttestationCommittees_of_computeOnChainAggregate
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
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
      checkAttestationCommittees config state aggregate = .ok ())
    -- The network aggregates join into the on-chain aggregate `attestation`.
    (joined : computeOnChainAggregate electra networkAggregates = .ok (some attestation)) :
    -- The on-chain aggregate passes the committee check, which the attestation step needs.
    checkAttestationCommittees config state attestation = .ok () := by
  obtain ⟨ordered, permuted, sorted, heads, bitsEq, -, first, firstHead, firstData⟩ :=
    computeOnChainAggregate_spec joined
  have inNetwork : ∀ keyed ∈ ordered, keyed.2 ∈ networkAggregates :=
    fun keyed member => permuted.mem_iff.mp (List.mem_map_of_mem member)
  obtain ⟨named, -, committeesEq⟩ :=
    committees_of_ordered one distinct joined permuted sorted heads
  have firstMember : first ∈ ordered := List.mem_of_head? firstHead
  have attestationData : attestation.data = data :=
    firstData.trans (sameData first.2 (inNetwork first firstMember))
  -- Each sorted aggregate passes the index check, and the walk over its own committee alone.
  have each : ∀ keyed ∈ ordered,
      (if .glamsterdam ≤ fork then data.index < 2 else data.index = 0) ∧
      attestationCommitteesSize config state data keyed.2.aggregationBits.bits fork [keyed.1] 0 =
        .ok keyed.2.aggregationBits.bits.size := by
    intro keyed member
    have passed := (checkAttestationCommittees_eq_ok_iff_of_electra electra).mp
      (checked keyed.2 (inNetwork keyed member))
    rwa [named keyed member, sameData keyed.2 (inNetwork keyed member)] at passed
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
  refine (checkAttestationCommittees_eq_ok_iff_of_electra electra).mpr ⟨?_, ?_⟩
  · rw [attestationData]
    exact (each first firstMember).1
  · simpa [List.map_map, Function.comp_def, committeesEq, attestationData] using walked

/-- From Electra, an aggregate of one committee, sized to it, with an attester, passes the check. -/
private theorem checkAttestationCommittees_of_single
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {config : Config} {aggregate : Attestation preset fork} {index : CommitteeIndex}
    {committee : Array ValidatorIndex} {participants : List ValidatorIndex}
    -- The data index is allowed for the fork.
    (validIndex : isValidDataIndex fork aggregate.data.index = true)
    -- The committee bits name that one committee.
    (one : getCommitteeIndices (aggregate.committeeBits electra) = [index])
    -- The target is the epoch of the slot.
    (slotEpoch : aggregate.data.target.epoch = computeEpochAtSlot preset aggregate.data.slot)
    -- The committee index is below the count of committees in each slot of the target epoch.
    (inRange : index < getCommitteeCountPerSlot config state aggregate.data.target.epoch)
    -- The committee at `index` is `committee`.
    (committeeOk : getBeaconCommittee config state aggregate.data.slot index = .ok committee)
    -- The bits have one bit per member of it.
    (sized : aggregate.aggregationBits.bits.size = committee.size)
    -- The attesters of the aggregate are `participants`.
    (participantsOk : getAttestingIndices config state aggregate = .ok participants)
    -- At least one validator attests.
    (nonempty : participants ≠ []) :
    -- The committee check passes.
    checkAttestationCommittees config state aggregate = .ok () := by
  -- The participants are read from the shuffle of the epoch of the slot, which checked the count.
  obtain ⟨active, shuffled, shuffleOk, -⟩ :=
    (getAttestingIndices_ok participantsOk).resolve_left nonempty
  have countOk := getCommitteeCountPerSlotChecked_of_attesterShuffle (config := config) shuffleOk
  rw [← slotEpoch] at countOk
  -- The committee alone has the participants as its attesters, so it has one.
  obtain ⟨attesters, attestersOk⟩ := committeeAttesters_ok sized
  have someAttester : attesters ≠ [] := by
    obtain ⟨validator, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨committee', here, committeeOk', hereOk, inHere⟩ :=
      (mem_getAttestingIndices_of_single electra one validator).mp ⟨_, participantsOk, member⟩
    rw [committeeOk, Except.ok.injEq] at committeeOk'
    subst committeeOk'
    rw [attestersOk, Except.ok.injEq] at hereOk
    exact hereOk ▸ List.ne_nil_of_mem inHere
  refine (checkAttestationCommittees_eq_ok_iff_of_electra electra).mpr ⟨?_, ?_⟩
  · by_cases gloas : .glamsterdam ≤ fork
    · rw [ite_eq_left gloas]
      exact UInt64.lt_of_le_of_lt ((isValidDataIndex_of_gloas gloas).mp validIndex) (by decide)
    · rw [ite_eq_right gloas]
      exact (isValidDataIndex_of_lt_gloas gloas).mp validIndex
  · rw [one, attestationCommitteesSize_cons, countOk, committeeOk]
    simp only [liftAccessor, mapError_ok_bind, ensure, inRange, ↓reduceIte, ok_bind,
      attestersOk, someAttester, attestationCommitteesSize_nil, ne_eq, not_false_eq_true,
      Nat.zero_add, sized]

/-- From Electra, an aggregate passing its checks in one committee passes the committee check. -/
theorem AggregateChecksPass.checkAttestationCommittees
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {config : Config} {checks : SignatureChecks} {aggregate : Attestation preset fork}
    {index : CommitteeIndex}
    -- The data index is allowed for the fork.
    (validIndex : isValidDataIndex fork aggregate.data.index = true)
    -- The committee bits name that one committee.
    (one : getCommitteeIndices (aggregate.committeeBits electra) = [index])
    -- The aggregate passes its checks in the committee at `index`.
    (pass : AggregateChecksPass config checks state aggregate index) :
    -- The committee check passes.
    checkAttestationCommittees config state aggregate = .ok () :=
  let ⟨_, committeeOk, sized⟩ := pass.sized
  let ⟨_, participantsOk, nonempty⟩ := pass.attested
  checkAttestationCommittees_of_single electra validIndex one pass.slotEpoch pass.inRange
    committeeOk sized participantsOk nonempty

/-- The active validators of an aggregate passing its checks, times its committees, fit 64 bits. -/
theorem AggregateChecksPass.length_mul_lt {config : Config} {checks : SignatureChecks}
    {aggregate : Attestation preset fork} {index : CommitteeIndex}
    -- The preset allows fewer than `2^24` committees in an epoch.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round, as mainnet and minimal do.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- The aggregate passes its checks in the committee at `index`.
    (pass : AggregateChecksPass config checks state aggregate index) :
    -- The active count times the committee count of the epoch of its slot fits in 64 bits.
    (getActiveValidatorIndices state (computeEpochAtSlot preset aggregate.data.slot)).length *
      ((getCommitteeCountPerSlot config state
        (computeEpochAtSlot preset aggregate.data.slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
  -- The shuffle that the participants are cut from has at most `2^40` active validators.
  obtain ⟨participants, participantsOk, nonempty⟩ := pass.attested
  obtain ⟨active, shuffled, shuffleOk, -⟩ :=
    (getAttestingIndices_ok participantsOk).resolve_left nonempty
  have few :=
    (length_getActiveValidatorIndices_le_of_attesterShuffle shuffleOk).resolve_left shuffles
  -- Before PQ each slot has at most the preset's committees.
  have perSlot : (getCommitteeCountPerSlot config state
      (computeEpochAtSlot preset aggregate.data.slot)).toNat ≤
      (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat := by
    rw [toNat_getCommitteeCountPerSlot pass.before
      (length_getActiveValidatorIndices_lt_of_attesterShuffle shuffleOk)]
    simp only [UInt64.toNat_max, UInt64.toNat_one]
    omega
  calc _ ≤ 2 ^ 40 * ((max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat) :=
        Nat.mul_le_mul few (Nat.mul_le_mul_right _ perSlot)
    _ < 2 ^ 40 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_left small (by decide)
    _ = 2 ^ 64 := by norm_num

/-- From Electra, the on-chain aggregate of accepted aggregates of one data passes two checks. -/
theorem onChainAggregate_checks_of_gossip
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (before : fork < .pq)
    {config : Config} {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    -- The signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Gossip accepts each of them, at a store whose state for their vote is the state.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.blockStateAtEpoch config fork .bls data.beaconBlockRoot data.target.epoch = .ok state)
    -- From Gloas, the registry of that state is within its limit; before, its type bounds it.
    (within : .glamsterdam ≤ fork → state.RegistryWithinLimit)
    -- The preset allows fewer than `2^24` committees in an epoch, as mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round, as mainnet and minimal do.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- Their committees differ.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- Their aggregates join into the on-chain aggregate `attestation`.
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation)) :
    -- The on-chain aggregate passes the committee check at the state.
    checkAttestationCommittees config state attestation = .ok () ∧
      -- It has an indexed form `indexed` at the state.
      ∃ indexed, getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
        -- That indexed form passes the indexed check with the BLS checks at the state.
        isValidIndexedAttestation config .bls state indexed = .ok true := by
  -- Each network aggregate names one committee, and passes its checks at the state of the vote.
  have each : ∀ aggregate ∈ signedAggregates.map (·.message.aggregate),
      aggregate.data = data ∧ isValidDataIndex fork aggregate.data.index = true ∧
        ∃ index, getCommitteeIndices (aggregate.committeeBits electra) = [index] ∧
          AggregateChecksPass config .bls state aggregate index := by
    intro aggregate member
    obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, _, _, _, acceptedOne, voteState⟩ := accepted signed signedMember
    obtain ⟨validIndex, index, one, inCommittee⟩ :=
      (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp acceptedOne
    obtain ⟨other, otherOk, pass⟩ := AggregateChecksPass.of_accept before inCommittee
    -- Gossip reads the state of the vote, which is the state.
    rw [voteState_of_lt_pq before, sameData signed signedMember, voteState,
      Except.ok.injEq] at otherOk
    subst otherOk
    exact ⟨sameData signed signedMember, validIndex, index, one, pass⟩
  have checked : ∀ aggregate ∈ signedAggregates.map (·.message.aggregate),
      checkAttestationCommittees config state aggregate = .ok () := by
    intro aggregate member
    obtain ⟨-, validIndex, index, one, pass⟩ := each aggregate member
    exact pass.checkAttestationCommittees electra validIndex one
  have aggregatesData : ∀ aggregate ∈ signedAggregates.map (·.message.aggregate),
      aggregate.data = data := fun aggregate member => (each aggregate member).1
  have single : ∀ aggregate ∈ signedAggregates.map (·.message.aggregate),
      ∃ index committee, getCommitteeIndices (aggregate.committeeBits electra) = [index] ∧
        getBeaconCommittee config state data.slot index = .ok committee ∧
        aggregate.aggregationBits.bits.size = committee.size := by
    intro aggregate member
    obtain ⟨sameDataOf, -, index, one, pass⟩ := each aggregate member
    obtain ⟨committee, committeeOk, sized⟩ := pass.sized
    exact ⟨index, committee, one, sameDataOf ▸ committeeOk, sized⟩
  -- The attesters of each network aggregate at the state.
  obtain ⟨signers, attesters⟩ : ∃ signers, List.Forall₂ (fun aggregate indices =>
      getAttestingIndices config state aggregate = .ok indices)
      (signedAggregates.map (·.message.aggregate)) signers := by
    refine ⟨(signedAggregates.map (·.message.aggregate)).map fun aggregate =>
      match getAttestingIndices config state aggregate with
      | .ok indices => indices
      | .error _ => [], ?_⟩
    refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun aggregate member => ?_)
    obtain ⟨-, -, _, -, pass⟩ := each aggregate member
    obtain ⟨participants, participantsOk, -⟩ := pass.attested
    simp only [participantsOk]
  -- The join has a first aggregate, whose checks give the epoch of the slot and the bound.
  obtain ⟨first, firstMember⟩ : ∃ aggregate, aggregate ∈ signedAggregates.map
      (·.message.aggregate) := by
    cases list : signedAggregates.map (·.message.aggregate) with
    | nil => simp [list, computeOnChainAggregate] at joined
    | cons first rest => exact ⟨first, List.mem_cons_self⟩
  obtain ⟨firstData, -, _, -, firstPass⟩ := each first firstMember
  have slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot :=
    firstData ▸ firstPass.slotEpoch
  have fits := firstData ▸ firstPass.length_mul_lt small shuffles
  have within : state.RegistryWithinLimit := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact within gloas
    · exact state.validators.size_le (Nat.lt_of_not_le gloas)
  have disjoint := nodup_flatten_of_distinct_committees within fits aggregatesData slotEpoch
    checked distinct attesters
  refine ⟨checkAttestationCommittees_of_computeOnChainAggregate aggregatesData
    (fun aggregate member => by
      obtain ⟨-, -, index, one, -⟩ := each aggregate member
      exact ⟨index, one⟩) distinct checked joined,
    isValidIndexedAttestation_of_computeOnChainAggregate before aggregatesData single distinct
      (fun aggregate member => ?_) attesters disjoint joined⟩
  obtain ⟨-, -, _, -, pass⟩ := each aggregate member
  exact pass.valid

/-- At every fork, accepted aggregates of one data, if any, have its slot's epoch as target. -/
theorem slotEpoch_of_gossip {config : Config} {checks : SignatureChecks}
    {signedAggregates : List (SignedAggregateAndProof preset fork)} {data : AttestationData}
    -- Assume that the signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Assume that gossip accepts each of them.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
        .ok .accept)
    -- Assume that there is one.
    (nonempty : signedAggregates ≠ []) :
    -- The target epoch of the data is the epoch of its slot.
    data.target.epoch = computeEpochAtSlot preset data.slot := by
  obtain ⟨signed, member⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨_, _, _, _, acceptedOne⟩ := accepted signed member
  rw [← sameData signed member]
  exact slotEpoch_of_validateAggregateAndProof_eq_accept acceptedOne

/-- From Electra, within one fork, the on-chain aggregate passes two checks at a later state. -/
theorem onChainAggregate_checks_of_gossip_of_runKept
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    (before : fork < .pq)
    {config : Config} {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    -- The later state `block` can be the one at which a block runs the attestation.
    {common block : BeaconState preset fork}
    -- The signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Gossip accepts each of them, at a store whose state for their vote is the vote state.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.blockStateAtEpoch config fork .bls data.beaconBlockRoot data.target.epoch = .ok state)
    -- From Gloas, the registry of that state is within its limit; before, its type bounds it.
    (within : .glamsterdam ≤ fork → state.RegistryWithinLimit)
    -- The preset allows fewer than `2^24` committees in an epoch, as mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round, as mainnet and minimal do.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- Their committees differ.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- Their aggregates join into the on-chain aggregate `attestation`.
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation))
    -- The vote state follows the common state by a run.
    (voteRun : RunKept common state)
    -- The state of the block follows the common state by a run.
    (blockRun : RunKept common block)
    -- The vote state keeps what a signature check reads in the common state.
    (voteContext : SigningContextKept common state)
    -- The state of the block keeps what a signature check reads in the common state.
    (blockContext : SigningContextKept common block)
    -- The epoch of the slot is at most the last epoch of the lookahead of the common state.
    -- Two branches that split earlier can read different mixes, and so different committees.
    (final : (computeEpochAtSlot preset data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The vote run ends before the mix that the seed of that epoch reads is written again.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The block run ends before the mix that the seed of that epoch reads is written again.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The on-chain aggregate passes the committee check at the state of the block.
    checkAttestationCommittees config block attestation = .ok () ∧
      -- It has an indexed form `indexed` at that state.
      ∃ indexed, getIndexedAttestation config block attestation (.absent before) = .ok indexed ∧
        -- That indexed form passes the indexed check with the BLS checks at that state.
        isValidIndexedAttestation config .bls block indexed = .ok true := by
  obtain ⟨checked, valid⟩ := onChainAggregate_checks_of_gossip electra before sameData accepted
    within small shuffles distinct joined
  -- The attestation has the shared data, and gossip checked that its target is its slot's epoch.
  have attestationData : attestation.data = data :=
    computeOnChainAggregate_data (fun aggregate member => by
      obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
      exact sameData signed signedMember) joined
  have slotEpoch : attestation.data.target.epoch =
      computeEpochAtSlot preset attestation.data.slot := by
    rw [attestationData]
    exact slotEpoch_of_gossip sameData (fun signed member => by
      obtain ⟨seen, store, statuses, time, acceptedOne, -⟩ := accepted signed member
      exact ⟨seen, store, statuses, time, acceptedOne⟩)
      (fun empty => by simp [empty, computeOnChainAggregate] at joined)
  -- The activity of that epoch is fixed in the common state.
  have fixed : computeEpochAtSlot preset data.slot ≤ activityFixedEpoch common := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := (computeEpochAtSlot preset data.slot).toNat_lt
    omega
  rw [← attestationData] at final fixed voteInRing blockInRing
  exact voteRun.attestationChecks electra before blockRun voteContext blockContext final fixed
    voteInRing blockInRing slotEpoch checked valid

/-- **In one fork from Electra, the step accepts the on-chain aggregate of accepted aggregates.** -/
theorem processAttestation_onChainAggregate_of_gossip
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    (before : fork < .pq)
    -- Below are the premises of the checks after gossip and of the step, less those proved here.
    {config : Config} {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {common block : BeaconState preset fork} {budget scoreBound : Nat} (parentSlot : Slot)
    -- Assume that the signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Assume that gossip with the BLS checks accepts each, with `state` as the state of their vote.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.blockStateAtEpoch config fork .bls data.beaconBlockRoot data.target.epoch = .ok state)
    -- Assume that from Gloas the registry of `state` is in its limit; before, its type bounds it.
    (within : .glamsterdam ≤ fork → state.RegistryWithinLimit)
    -- Assume that the preset allows under `2^24` committees in an epoch, as mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round, as mainnet and minimal do.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- Assume that their committees differ.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- Assume that they join into `attestation`.
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation))
    -- Assume that `state` follows `common` by a run that keeps the committees.
    (voteRun : RunKept common state)
    -- Assume that `block` follows `common` by a run that keeps the committees.
    (blockRun : RunKept common block)
    -- Assume that `state` keeps what a signature check reads in `common`.
    (voteContext : SigningContextKept common state)
    -- Assume that `block` keeps what a signature check reads in `common`.
    (blockContext : SigningContextKept common block)
    -- Assume that the epoch of the slot is within the lookahead of `common`.
    -- Two branches that split earlier can read different mixes, and so different committees.
    (final : (computeEpochAtSlot preset data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume that the preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume that the run to `state` ends before the mix for the seed of that epoch is rewritten.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume that the run to `block` ends before the mix for the seed of that epoch is rewritten.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume that the buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- Assume that from Gloas it reaches the slot before the first slot of the previous epoch.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Assume that the slot of `block` plus the length of that buffer fits.
    (slotRoom : block.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Assume that the increment of effective balance is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Assume that the product of that increment with the reward factor fits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Assume that `block` is within the budget `budget` and the score bound `scoreBound`.
    (holds : WithinBudget budget scoreBound block)
    -- Assume that the lists of participation flags of `block` have one entry per validator.
    (participation : ParticipationMatches block)
    -- Assume that the budget leaves room for the rewards of each validator of `block`.
    (room : budget + block.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Assume that the target is the current or the previous epoch of `block`.
    (recent : data.target.epoch = getPreviousEpoch block ∨
      data.target.epoch = getCurrentEpoch block)
    -- Assume that the slot of `block` is after the slot of the data.
    (past : data.slot.toNat < block.slot.toNat)
    -- Assume that the slot of `block` is at least the slot of the data plus the inclusion delay.
    (early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ block.slot.toNat)
    -- Assume that the source is the justified checkpoint of the target epoch in `block`.
    (source : data.source =
      if data.target.epoch = getCurrentEpoch block then block.currentJustifiedCheckpoint
      else block.previousJustifiedCheckpoint)
    -- Assume that from Gloas a vote for the block of its own slot has index 0.
    (payloadIndex : .glamsterdam ≤ fork →
      isAttestationSameSlot block data = .ok true → data.index = 0)
    -- Assume that from Gloas each pending payment has room for the validators that may weigh it.
    (paid : PaymentRoom block)
    -- Assume that the proposer of the slot of `block` is a validator of its registry.
    (proposer : ∃ index, getBeaconProposerIndex block = .ok index ∧
      index.toNat < block.validators.data.size) :
    -- The step with the BLS checks accepts the on-chain aggregate at `block`, with a state `after`.
    ∃ after, processAttestation config .bls block parentSlot attestation = .ok after ∧
      -- The rest holds for the attesters `attesters` of the on-chain aggregate at `block`.
      ∀ attesters, getAttestingIndices config block attestation = .ok attesters →
        -- If the root of the target epoch in `block` is the root of the target, the rest holds.
        getBlockRoot block data.target.epoch = .ok data.target.root →
        -- Each attester then holds the timely target flag in the flags of `after` for that epoch.
        ∀ attester ∈ attesters, TargetFlagAt (recentParticipation after
          (Nat.le_trans (by decide) electra) (data.target.epoch == getCurrentEpoch block))
          attester.toNat := by
  -- The on-chain aggregate has the shared data.
  have aggregateData : attestation.data = data :=
    computeOnChainAggregate_data (fun aggregate member => by
      obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
      exact sameData signed signedMember) joined
  -- Gossip and the runs give the committee check and the signature check at `block`.
  obtain ⟨committees, valid⟩ := onChainAggregate_checks_of_gossip_of_runKept electra before
    sameData accepted within small shuffles distinct joined voteRun blockRun voteContext
    blockContext final lookahead voteInRing blockInRing
  -- From Electra the one-epoch slot limit does not apply: EIP-7045 removes it in Deneb.
  -- The target must still be in the current or previous epoch, which `recent` gives.
  have deadline : fork < .dencun →
      block.slot.toNat ≤ data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat := fun dencun =>
    absurd (Nat.le_trans (by decide : Base.Fork.dencun ≤ .pectra) electra)
      (Nat.not_le_of_lt dencun)
  -- Gossip checked that the target is the epoch of the slot.
  have slotEpoch := slotEpoch_of_gossip sameData (fun signed member => by
    obtain ⟨seen, store, statuses, time, acceptedOne, -⟩ := accepted signed member
    exact ⟨seen, store, statuses, time, acceptedOne⟩)
    (fun empty => by simp [empty, computeOnChainAggregate] at joined)
  subst aggregateData
  exact processAttestation_exists_ok (Nat.le_trans (by decide) electra) parentSlot roots gloasRoots
    slotRoom increment scaled holds participation room recent slotEpoch past (fun _ => early)
    (fun pq => absurd before (Nat.not_lt_of_le pq)) deadline committees source payloadIndex paid
    (fun _ => valid) (fun pq => absurd before (Nat.not_lt_of_le pq)) proposer

/-! ## From PQ: gossip aggregates to block step and merged proof -/

/-- An epoch within the seed lookahead of a state has its activity fixed there. -/
private theorem le_activityFixedEpoch_of_final {epoch : Epoch}
    -- The epoch is at most the current epoch of `state` plus `MIN_SEED_LOOKAHEAD`.
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    -- The activity of the epoch is fixed in `state`.
    epoch ≤ activityFixedEpoch state := by
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have := epoch.toNat_lt
  omega

open Cryptography.Xmss in
/-- From PQ, gossip acceptance at the vote state gives the aggregate checks and proof. -/
private theorem gossip_pq {config : Config} {checks : SignatureChecks}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {seen : Seen} {store : Store preset}
    {statuses : PayloadStatuses} {signed : SignedAggregateAndProof preset fork}
    {currentTimeMs : UInt64} {vote : BeaconState preset fork}
    -- Gossip accepts the signed aggregate and proof.
    (accepted : validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
      .ok .accept)
    -- The store's vote state for the aggregate is `vote`.
    (voteOk : store.voteState config fork checks signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok vote) :
    -- The data index is 0 or 1.
    signed.message.aggregate.data.index ≤ 1 ∧
    ∃ index active shuffled committee participants statements,
      -- The aggregate names the one committee `index`.
      getCommitteeIndices (signed.message.aggregate.committeeBits (Nat.le_trans (by decide) pq)) =
        [index] ∧
      -- The target is the epoch of the slot.
      signed.message.aggregate.data.target.epoch =
        computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
      -- The committee index is below the count of committees in each slot of the target epoch.
      index < getCommitteeCountPerSlot config vote signed.message.aggregate.data.target.epoch ∧
      -- The shuffle of the epoch of the slot at `vote` is `(active, shuffled)`.
      attesterShuffle vote (computeEpochAtSlot preset signed.message.aggregate.data.slot) =
        .ok (active, shuffled) ∧
      -- The committee cut from it at `index` is `committee`.
      beaconCommitteeOf preset signed.message.aggregate.data.slot index
        (getCommitteeCountPerSlot config vote
          (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
        .ok committee ∧
      -- The bits have one bit per member of it.
      signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
      -- The attesters cut from the shuffle are `participants`.
      attestingIndicesOf signed.message.aggregate
        (getCommitteeCountPerSlot config vote
          (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
        .ok participants ∧
      -- There is one.
      participants ≠ [] ∧
      -- The statements of the aggregate at `vote` are `statements`.
      attestationStatementsOf config vote pq signed.message.aggregate
        (getCommitteeCountPerSlot config vote
          (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
        .ok statements ∧
      -- The proof of the aggregate proves them.
      checks.xmss.verifyAggregates statements ⟨(signed.message.proof pq).data⟩ = true := by
  obtain ⟨indexBound, index, one, inCommittee⟩ :=
    (validateAggregateAndProof_eq_accept_iff_of_pq pq).mp accepted
  obtain ⟨_, _, st, active, shuffled, committee, participants, -, -, -, -, -, -, -, -,
    slotEpoch, stOk, inRange, shuffleOk, cut, sized, attesting, nonempty, -, -,
    ⟨statements, stated, verified⟩, -⟩ :=
    (validateAggregateInCommittee_eq_accept_iff_exists_of_pq pq).mp inCommittee
  rw [voteOk, Except.ok.injEq] at stOk
  subst stOk
  exact ⟨indexBound, index, active, shuffled, committee, participants, statements, one, slotEpoch,
    inRange, shuffleOk, cut, sized, attesting, nonempty, stated, verified⟩

/-- From PQ, a single-committee aggregate passing gossip checks passes the committee check. -/
private theorem checkAttestationCommittees_single_pq {config : Config}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {aggregate : Attestation preset fork} {index : CommitteeIndex}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} {committee : Array ValidatorIndex}
    {participants : List ValidatorIndex}
    -- The data index is at most 1.
    (indexBound : aggregate.data.index ≤ 1)
    -- The aggregate names one committee `index`.
    (one : getCommitteeIndices (aggregate.committeeBits (Nat.le_trans (by decide) pq)) = [index])
    -- The target epoch is the epoch of the slot.
    (slotEpoch : aggregate.data.target.epoch = computeEpochAtSlot preset aggregate.data.slot)
    -- The committee index is below the count of committees in each slot of the target epoch.
    (inRange : index < getCommitteeCountPerSlot config state aggregate.data.target.epoch)
    -- The attester shuffle for the slot's epoch succeeds.
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset aggregate.data.slot) =
      .ok (active, shuffled))
    -- The committee cut at `index` returns `committee`.
    (cut : beaconCommitteeOf preset aggregate.data.slot index
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset aggregate.data.slot))
        active shuffled = .ok committee)
    -- The aggregation bits match the committee size.
    (sized : aggregate.aggregationBits.bits.size = committee.size)
    -- The attesting indices of the aggregate are `participants`.
    (attesting : attestingIndicesOf aggregate
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset aggregate.data.slot))
        active shuffled = .ok participants)
    -- At least one validator attests.
    (nonempty : participants ≠ []) :
    -- The aggregate passes the committee check at `state`.
    checkAttestationCommittees config state aggregate = .ok () := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  -- The shuffle reads the committee and the attesters, and from Gloas the index may be 1.
  refine checkAttestationCommittees_of_single (Nat.le_trans (by decide) pq)
    ((isValidDataIndex_of_gloas gloas).mpr indexBound) one slotEpoch inRange ?_ sized ?_ nonempty
  · rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk]
    exact cut
  · rw [getAttestingIndices_of_attesterShuffle shuffleOk]
    exact attesting

/-- One committee block gives a singleton list of attester groups. -/
private theorem groups_single {slot : Slot} {perSlot : UInt64} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} {bits : Array Bool} {index : CommitteeIndex}
    {committee : Array ValidatorIndex} {group : List ValidatorIndex}
    -- The committee cut at `index` returns `committee`.
    (committeeOk : beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee)
    -- Reading attesters from `bits` at offset 0 returns `group`.
    (groupOk : committeeAttesters bits 0 committee = .ok group) :
    -- The attester groups for `[index]` at offset 0 are `[group]`.
    committeesAttesterGroupsOf preset slot bits perSlot active shuffled [index] 0 =
      .ok [group] := by
  simp only [committeesAttesterGroupsOf, committeeOk, groupOk, bind, Except.bind, pure,
    Except.pure]

open Cryptography.Xmss in
/-- From PQ, a walk over blocks of bits, one per part, gives the keys and messages of the parts. -/
private theorem groups_statements {config : Config}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} {data : AttestationData}
    {bits : Array Bool} {domain : Domain} {root : Root}
    -- The attester domain for the target epoch is `domain`.
    (domainOk : getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    -- The signing root for `data` under `domain` is `root`.
    (rootOk : computeSigningRoot data domain = .ok root) :
    -- For any list of single-committee parts, keys, statements, and prefix bits:
    ∀ {parts : List (Attestation preset fork)} {keys : List CommitteeIndex}
      {statements : List (Array XMSSAggregateStatement)} {before : List Bool},
    -- Each part names one committee, and has one bit per member of it.
    List.Forall₂ (fun part key =>
      getCommitteeIndices (part.committeeBits (Nat.le_trans (by decide) pq)) = [key] ∧
      ∃ committee, beaconCommitteeOf preset data.slot key perSlot active shuffled =
        .ok committee ∧ part.aggregationBits.bits.size = committee.size) parts keys →
    -- Each part has its statements.
    List.Forall₂ (fun part own =>
      attestationStatementsOf config state pq part perSlot active shuffled = .ok own) parts
      statements →
    -- Each part has the data.
    (∀ part ∈ parts, part.data = data) →
    -- The bits are a prefix, then the bits of the parts.
    bits.toList = before ++ parts.flatMap (·.aggregationBits.bits.toList) →
    -- The walk after the prefix gives groups `groups` of attesters.
    ∃ groups, committeesAttesterGroupsOf preset data.slot bits perSlot active shuffled keys
        before.length = .ok groups ∧
      -- The keys of the statements are the leanXMSS keys of those groups.
      (statements.flatMap (·.toList)).map (·.pubkeys.toList.map some) =
        groups.map (·.map fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey)) ∧
      -- Each statement signs the root.
      ∀ statement ∈ statements.flatMap (·.toList), statement.message = padToMessage root
  | [], [], [], before, .nil, .nil, _, _ => ⟨[], rfl, rfl, by simp⟩
  | part :: parts, key :: keys, own :: statements, before, .cons ⟨one, committee, committeeOk,
      sized⟩ single, .cons ownOk stated, sameData, split => by
    have partData := sameData part List.mem_cons_self
    rw [List.flatMap_cons, ← List.append_assoc] at split
    obtain ⟨here, hereOk⟩ := committeeAttesters_ok sized
    have inBits := committeeAttesters_block split sized
    obtain ⟨there, thereOk, keysEq, messages⟩ := groups_statements pq domainOk rootOk single stated
      (fun other member => sameData other (List.mem_cons_of_mem _ member)) split
    have blockLength : part.aggregationBits.bits.toList.length = committee.size := by simp [sized]
    rw [List.length_append, blockLength] at thereOk
    obtain ⟨domain', root', groups', domainOk', rootOk', groupsOk', keysOk', messagesOk'⟩ :=
      (attestationStatementsOf_eq_ok_iff pq).mp ownOk
    rw [partData, domainOk, Except.ok.injEq] at domainOk'
    subst domainOk'
    rw [partData, rootOk, Except.ok.injEq] at rootOk'
    subst rootOk'
    rw [one, partData, groups_single committeeOk hereOk, Except.ok.injEq] at groupsOk'
    subst groupsOk'
    refine ⟨here :: there, ?_, ?_, ?_⟩
    · simp only [committeesAttesterGroupsOf, committeeOk, inBits, hereOk, thereOk,
        bind, Except.bind, pure, Except.pure]
    · rw [List.flatMap_cons, List.map_append, keysOk', keysEq]
      rfl
    · intro statement member
      rcases List.mem_append.mp (List.flatMap_cons ▸ member) with inOwn | inRest
      · exact messagesOk' statement (Array.mem_toList_iff.mp inOwn)
      · exact messages statement inRest

open Cryptography.Xmss in
/-- From PQ, statements of a joined attestation equal the concatenation of its parts' statements. -/
private theorem attestationStatementsOf_join {config : Config}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    {attestation : Attestation preset fork} {parts : List (Attestation preset fork)}
    {keys : List CommitteeIndex} {statements : List (Array XMSSAggregateStatement)}
    -- Every part shares the attestation's data.
    (sameData : ∀ part ∈ parts, part.data = attestation.data)
    -- Each part names one committee with matching bit length.
    (single : List.Forall₂ (fun part key =>
      getCommitteeIndices (part.committeeBits (Nat.le_trans (by decide) pq)) = [key] ∧
      ∃ committee, beaconCommitteeOf preset attestation.data.slot key perSlot active shuffled =
        .ok committee ∧ part.aggregationBits.bits.size = committee.size) parts keys)
    -- The attestation's committees are `keys`.
    (committeesEq :
      getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq)) = keys)
    -- The attestation's bits are the concatenated bits of `parts`.
    (bitsEq : attestation.aggregationBits.bits.toList =
      parts.flatMap (·.aggregationBits.bits.toList))
    -- Each part produces its statements at `state`.
    (stated : List.Forall₂ (fun part own =>
      attestationStatementsOf config state pq part perSlot active shuffled = .ok own) parts
      statements) :
    -- The joined attestation produces the concatenated statements.
    attestationStatementsOf config state pq attestation perSlot active shuffled =
      .ok (statements.flatMap (·.toList)).toArray := by
  obtain ⟨domain, domainOk⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch)
  obtain ⟨root, rootOk⟩ := computeSigningRoot_total attestation.data
    (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  obtain ⟨groups, groupsOk, keysEq, messages⟩ := groups_statements pq domainOk rootOk single
    stated sameData (before := []) (by rw [List.nil_append, bitsEq])
  refine (attestationStatementsOf_eq_ok_iff pq).mpr ⟨domain, root, groups, domainOk, rootOk,
    by rw [committeesEq]; exact groupsOk, by simpa using keysEq, ?_⟩
  intro statement member
  exact messages statement (by simpa using member)

open Cryptography.Xmss in
/-- From PQ, gossip-accepted aggregates join into an attestation checked at the vote state. -/
private theorem join_at_vote_pq {config : Config} {checks : SignatureChecks}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {signedAggregates ordered : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {vote : BeaconState preset fork}
    -- Every aggregate carries the shared data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Gossip accepts each aggregate at a store whose vote state is `vote`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.voteState config fork checks data.beaconBlockRoot data.target.epoch = .ok vote)
    -- Joining them yields `attestation`.
    (joined : computeOnChainAggregate (Nat.le_trans (by decide) pq)
      (signedAggregates.map (·.message.aggregate)) = .ok (some attestation))
    -- `ordered` is a permutation of `signedAggregates`.
    (permuted : ordered.Perm signedAggregates)
    -- The committees of `ordered` strictly increase.
    (increasing : (ordered.flatMap fun signed =>
      getCommitteeIndices (signed.message.aggregate.committeeBits
        (Nat.le_trans (by decide) pq))).Pairwise (· < ·)) :
    -- The joined attestation has the shared data.
    attestation.data = data ∧
    -- The target is the epoch of the slot.
    data.target.epoch = computeEpochAtSlot preset data.slot ∧
    -- The joined attestation passes the committee check at `vote`.
    checkAttestationCommittees config vote attestation = .ok () ∧
    ∃ statements : List (Array XMSSAggregateStatement),
      -- The proof of each aggregate of `ordered` proves its own statements.
      List.Forall₂ (fun signed own =>
        checks.xmss.verifyAggregates own ⟨(signed.message.proof pq).data⟩ = true) ordered
        statements ∧
      -- The statements of the joined attestation at `vote` are theirs, one after another.
      getAttestationStatements config vote pq attestation =
        .ok (statements.flatMap (·.toList)).toArray := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  -- Committees that strictly increase in some order differ.
  have distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
      getCommitteeIndices (aggregate.committeeBits electra)).Nodup := by
    rw [List.flatMap_map]
    exact (permuted.flatMap_right _).nodup_iff.mp (increasing.imp UInt64.ne_of_lt)
  have each : ∀ signed ∈ signedAggregates,
      data.index ≤ 1 ∧
      ∃ index active shuffled committee participants statements,
        getCommitteeIndices (signed.message.aggregate.committeeBits electra) = [index] ∧
        data.target.epoch = computeEpochAtSlot preset data.slot ∧
        index < getCommitteeCountPerSlot config vote data.target.epoch ∧
        attesterShuffle vote (computeEpochAtSlot preset data.slot) = .ok (active, shuffled) ∧
        beaconCommitteeOf preset data.slot index
          (getCommitteeCountPerSlot config vote (computeEpochAtSlot preset data.slot)) active
            shuffled = .ok committee ∧
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        attestingIndicesOf signed.message.aggregate
          (getCommitteeCountPerSlot config vote (computeEpochAtSlot preset data.slot)) active
            shuffled = .ok participants ∧
        participants ≠ [] ∧
        attestationStatementsOf config vote pq signed.message.aggregate
          (getCommitteeCountPerSlot config vote (computeEpochAtSlot preset data.slot)) active
            shuffled = .ok statements ∧
        checks.xmss.verifyAggregates statements ⟨(signed.message.proof pq).data⟩ = true := by
    intro signed member
    obtain ⟨_, _, _, _, acceptedOne, voteOk⟩ := accepted signed member
    rw [← sameData signed member] at voteOk
    have got := gossip_pq pq acceptedOne voteOk
    rw [sameData signed member] at got
    exact got
  have aggregatesData : ∀ aggregate ∈ signedAggregates.map (·.message.aggregate),
      aggregate.data = data := by
    intro aggregate member
    obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
    exact sameData signed signedMember
  have attestationData : attestation.data = data :=
    computeOnChainAggregate_data aggregatesData joined
  obtain ⟨firstSigned, firstMember⟩ : ∃ signed, signed ∈ signedAggregates := by
    obtain ⟨_, perm, -, -, -, -, first, firstHead, -⟩ := computeOnChainAggregate_spec joined
    obtain ⟨signed, member, -⟩ := List.mem_map.mp
      (perm.subset (List.mem_map_of_mem (List.mem_of_mem_head? firstHead)))
    exact ⟨signed, member⟩
  obtain ⟨-, _, active, shuffled, _, _, _, -, slotEpoch, -, shuffleOk, -⟩ :=
    each firstSigned firstMember
  refine ⟨attestationData, slotEpoch, ?_, ?_⟩
  · refine checkAttestationCommittees_of_computeOnChainAggregate aggregatesData
      (fun aggregate member => ?_) distinct (fun aggregate member => ?_) joined
    · obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨-, index, -, -, -, -, -, one, -⟩ := each signed signedMember
      exact ⟨index, one⟩
    · obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨indexBound, index, active, shuffled, committee, participants, _, one, slotEpoch,
        inRange, shuffleOk, cut, sized, attesting, nonempty, -⟩ := each signed signedMember
      have dataOf := sameData signed signedMember
      exact checkAttestationCommittees_single_pq pq (by rw [dataOf]; exact indexBound) one
        (by rw [dataOf]; exact slotEpoch) (by rw [dataOf]; exact inRange)
        (by rw [dataOf]; exact shuffleOk) (by rw [dataOf]; exact cut) sized
        (by rw [dataOf]; exact attesting) nonempty
  · obtain ⟨keyed, keyedPerm, keyedSorted, heads, bitsEq, -⟩ := computeOnChainAggregate_spec joined
    obtain ⟨named, keysIncreasing, committeesEq⟩ := committees_of_ordered
      (fun aggregate member => by
        obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
        obtain ⟨-, index, -, -, -, -, -, one, -⟩ := each signed signedMember
        exact ⟨index, one⟩) distinct joined keyedPerm keyedSorted heads
    let key : Attestation preset fork → CommitteeIndex := fun aggregate =>
      (getCommitteeIndices (aggregate.committeeBits electra)).head?.getD 0
    have orderedOne : ∀ signed ∈ ordered,
        getCommitteeIndices (signed.message.aggregate.committeeBits electra) =
          [key signed.message.aggregate] := by
      intro signed member
      obtain ⟨-, index, -, -, -, -, -, one, -⟩ := each signed (permuted.subset member)
      simp only [key, one, List.head?_cons, Option.getD_some]
    have keyedEq : keyed = ordered.map fun signed =>
        (key signed.message.aggregate, signed.message.aggregate) := by
      refine List.Perm.eq_of_pairwise (le := fun a b => a.1 < b.1)
        (fun a b _ _ ab ba => absurd (UInt64.lt_trans ab ba) (UInt64.lt_irrefl _)) ?_ ?_ ?_
      · exact List.pairwise_map.mp keysIncreasing
      · have flat : ordered.flatMap (fun signed =>
            getCommitteeIndices (signed.message.aggregate.committeeBits electra)) =
            ordered.map (fun signed => key signed.message.aggregate) :=
          (List.flatMap_congr orderedOne).trans (List.flatMap_pure_eq_map _ ordered)
        rw [flat] at increasing
        exact List.pairwise_map.mpr (List.pairwise_map.mp increasing)
      · have entries : (keyed.map (·.2)).map (fun aggregate => (key aggregate, aggregate)) =
            keyed := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id keyed]
          exact List.map_congr_left fun k member => by
            simp [key, named k member]
        have mapped : ordered.map (fun signed =>
            (key signed.message.aggregate, signed.message.aggregate)) =
            (ordered.map (·.message.aggregate)).map fun aggregate =>
              (key aggregate, aggregate) := by
          rw [List.map_map]
          rfl
        rw [← entries, mapped]
        exact (keyedPerm.trans (permuted.map _).symm).map _
    rw [keyedEq] at committeesEq bitsEq
    obtain ⟨statements, stated⟩ := exists_forall₂ (xs := ordered) (R := fun signed own =>
        attestationStatementsOf config vote pq signed.message.aggregate
          (getCommitteeCountPerSlot config vote (computeEpochAtSlot preset data.slot)) active
            shuffled = .ok own ∧
        checks.xmss.verifyAggregates own ⟨(signed.message.proof pq).data⟩ = true) (by
      intro signed member
      obtain ⟨-, _, active', shuffled', _, _, own, -, -, -, shuffleOk', -, -, -, -, stated',
        verified⟩ := each signed (permuted.subset member)
      rw [shuffleOk, Except.ok.injEq, Prod.mk.injEq] at shuffleOk'
      obtain ⟨rfl, rfl⟩ := shuffleOk'
      exact ⟨own, stated', verified⟩)
    refine ⟨statements, forall₂_imp_of_mem stated fun _ _ _ both => both.2, ?_⟩
    rw [getAttestationStatements_of_attesterShuffle pq (by rw [attestationData]; exact shuffleOk)]
    refine attestationStatementsOf_join pq (parts := ordered.map (·.message.aggregate))
      (keys := ordered.map fun signed => key signed.message.aggregate)
      (fun aggregate member => ?_) ?_ (by rw [committeesEq, List.map_map]; rfl) ?_ ?_
    · obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
      rw [attestationData]
      exact sameData signed (permuted.subset signedMember)
    · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun signed member => ⟨orderedOne signed member, ?_⟩))
      obtain ⟨-, index, _, _, committee, -, -, one, -, -, shuffleOk', cut, sized, -⟩ :=
        each signed (permuted.subset member)
      rw [shuffleOk, Except.ok.injEq, Prod.mk.injEq] at shuffleOk'
      obtain ⟨rfl, rfl⟩ := shuffleOk'
      have keyEq : key signed.message.aggregate = index := by
        simp only [key, one, List.head?_cons, Option.getD_some]
      rw [keyEq, attestationData]
      exact ⟨committee, cut, sized⟩
    · rw [bitsEq, foldl_append_toList]
      simp [List.flatMap_map]
    · rw [attestationData]
      exact List.forall₂_map_left_iff.mpr (forall₂_imp_of_mem stated fun _ _ _ both => both.1)

/-- From PQ, states keeping the signing context of a common state agree on its leanXMSS keys. -/
private theorem xmssPubkey_eq_of_common (pq : .pq ≤ fork)
    {common one other : BeaconState preset fork}
    -- The state `one` keeps the signing context of `common`.
    (toOne : SigningContextKept common one)
    -- The state `other` keeps the signing context of `common`.
    (toOther : SigningContextKept common other)
    -- The registry of `one` holds the keys of its fork.
    (oneKeys : KeysOfFork one)
    -- The registry of `other` holds the keys of its fork.
    (otherKeys : KeysOfFork other) {position : Nat}
    -- The position is inside `common`'s validator registry.
    (inside : position < common.validators.data.size) :
    -- Both states hold the same leanXMSS key at `position`.
    other.validators.data[position]?.map (·.xmssPubkey) =
      one.validators.data[position]?.map (·.xmssPubkey) := by
  have found : common.validators.data[position]? = some common.validators.data[position] :=
    Array.getElem?_eq_getElem inside
  obtain ⟨v, vFound, vKey⟩ := validators_getElem?_of_validatorKeys_prefix toOne.keys found
  obtain ⟨w, wFound, wKey⟩ := validators_getElem?_of_validatorKeys_prefix toOther.keys found
  have vAt := oneKeys v (Array.mem_of_getElem? vFound)
  have wAt := otherKeys w (Array.mem_of_getElem? wFound)
  unfold Validator.KeysAt at vAt wAt
  rw [ite_eq_left pq] at vAt wAt
  rw [vFound, wFound]
  simp only [Option.map_some, Option.some.injEq]
  exact requestPubkey_injective (wAt.symm.trans (wKey.trans (vKey.symm.trans vAt)))

/-- Two runs from a common state agree on attester shuffle and committee count for an epoch. -/
private theorem shuffle_count_agree {config : Config} {common one other : BeaconState preset fork}
    -- The state `one` keeps active validators and mixes from `common`.
    (oneRun : RunKept common one)
    -- The state `other` keeps active validators and mixes from `common`.
    (otherRun : RunKept common other) {epoch : Epoch}
    -- The epoch is within the seed lookahead of `common`.
    (final : epoch.toNat ≤ (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Activity for the epoch is fixed at `common`.
    (fixed : epoch ≤ activityFixedEpoch common)
    -- The run to `one` ends before the mix that the seed of that epoch reads is written again.
    (oneInRing : (getCurrentEpoch one).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run to `other` ends before the mix that the seed of that epoch reads is written again.
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- Both states share the attester shuffle, committee count, and active indices.
    attesterShuffle other epoch = attesterShuffle one epoch ∧
      getCommitteeCountPerSlot config other epoch = getCommitteeCountPerSlot config one epoch ∧
      getActiveValidatorIndices one epoch = getActiveValidatorIndices common epoch := by
  obtain ⟨activeOne, checkedOne, seedOne⟩ := oneRun.seedKept final fixed oneInRing
  obtain ⟨activeOther, checkedOther, seedOther⟩ := otherRun.seedKept final fixed otherInRing
  refine ⟨?_, ?_, activeOne⟩
  · unfold attesterShuffle
    rw [seedOne, seedOther, checkedOne, checkedOther]
  · unfold getCommitteeCountPerSlot
    rw [activeOne, activeOther]

open Cryptography.Xmss in
/-- From PQ, two runs from a common state read the same statements of an attestation. -/
theorem getAttestationStatements_of_runKept_pq {config : Config}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {common one other : BeaconState preset fork} {attestation : Attestation preset fork}
    {statements : Array XMSSAggregateStatement}
    -- The state `one` keeps active validators and mixes from `common`.
    (oneRun : RunKept common one)
    -- The state `other` keeps active validators and mixes from `common`.
    (otherRun : RunKept common other)
    -- The state `one` keeps the signing context of `common`.
    (oneContext : SigningContextKept common one)
    -- The state `other` keeps the signing context of `common`.
    (otherContext : SigningContextKept common other)
    -- The registry of `one` holds the keys of its fork.
    (oneKeys : KeysOfFork one)
    -- The registry of `other` holds the keys of its fork.
    (otherKeys : KeysOfFork other)
    -- The attestation's epoch is within the seed lookahead of `common`.
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Activity for the attestation's epoch is fixed at `common`.
    (fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch common)
    -- The run to `one` ends before the mix that the seed of that epoch reads is written again.
    (oneInRing : (getCurrentEpoch one).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run to `other` ends before the mix that the seed of that epoch reads is written again.
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Reading statements at `one` gives `statements`.
    (stated : getAttestationStatements config one pq attestation = .ok statements) :
    -- Reading statements at `other` gives the same `statements`.
    getAttestationStatements config other pq attestation = .ok statements := by
  have domains := getDomain_eq_of_eq (config := config)
    (otherContext.forkVersions.trans oneContext.forkVersions.symm)
    (otherContext.genesisValidatorsRoot.trans oneContext.genesisValidatorsRoot.symm)
    DOMAIN_BEACON_ATTESTER attestation.data.target.epoch
  by_cases named :
      getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq)) = []
  · rw [getAttestationStatements_eq_ok_iff_of_nil pq named] at stated ⊢
    rw [domains]
    exact stated
  obtain ⟨shuffleEq, countEq, activeEq⟩ :=
    shuffle_count_agree (config := config) oneRun otherRun final fixed oneInRing otherInRing
  rw [getAttestationStatements_eq_ok_iff pq named] at stated ⊢
  obtain ⟨active, shuffled, shuffleOk, statementsOk⟩ := stated
  refine ⟨active, shuffled, by rw [shuffleEq]; exact shuffleOk, ?_⟩
  rw [countEq]
  obtain ⟨domain, root, groups, domainOk, rootOk, groupsOk, keysOk, messages⟩ :=
    (attestationStatementsOf_eq_ok_iff pq).mp statementsOk
  refine (attestationStatementsOf_eq_ok_iff pq).mpr ⟨domain, root, groups,
    by rw [domains]; exact domainOk, rootOk, groupsOk, ?_, messages⟩
  rw [keysOk]
  have attesters : getAttestingIndices config one attestation = .ok (sortedSet groups.flatten) := by
    rw [getAttestingIndices_of_attesterShuffle shuffleOk]
    have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
    simp only [attestingIndicesOf, electra, ↓reduceDIte, committeesAttestersOf_of_groups groupsOk,
      bind, Except.bind, pure, Except.pure]
  refine List.map_congr_left fun group member => List.map_congr_left fun index inGroup => ?_
  have active := mem_getActiveValidatorIndices_of_getAttestingIndices attesters
    (mem_sortedSet.mpr (List.mem_flatten.mpr ⟨group, member, inGroup⟩))
  rw [activeEq] at active
  exact (xmssPubkey_eq_of_common pq oneContext otherContext oneKeys otherKeys
    (lt_size_of_mem_getActiveValidatorIndices active)).symm

/-- Single-committee aggregates with distinct committees can be ordered by increasing committee. -/
private theorem exists_sorted_pq
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    -- Each aggregate names a single committee.
    (one : ∀ signed ∈ signedAggregates, ∃ index, getCommitteeIndices
      (signed.message.aggregate.committeeBits (Nat.le_trans (by decide) pq)) = [index])
    -- The aggregates cover distinct committees.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits (Nat.le_trans (by decide) pq))).Nodup) :
    -- Some permutation lists the committees in strictly increasing order.
    ∃ ordered : List (SignedAggregateAndProof preset fork), ordered.Perm signedAggregates ∧
      (ordered.flatMap fun signed => getCommitteeIndices
        (signed.message.aggregate.committeeBits (Nat.le_trans (by decide) pq))).Pairwise
        (· < ·) := by
  let key : SignedAggregateAndProof preset fork → CommitteeIndex := fun signed =>
    (getCommitteeIndices (signed.message.aggregate.committeeBits
      (Nat.le_trans (by decide) pq))).head?.getD 0
  have named : ∀ signed ∈ signedAggregates, getCommitteeIndices
      (signed.message.aggregate.committeeBits (Nat.le_trans (by decide) pq)) = [key signed] := by
    intro signed member
    obtain ⟨index, single⟩ := one signed member
    simp only [key, single, List.head?_cons, Option.getD_some]
  let ordered := signedAggregates.mergeSort fun a b => decide (key a ≤ key b)
  have permuted : ordered.Perm signedAggregates := List.mergeSort_perm _ _
  refine ⟨ordered, permuted, ?_⟩
  have flat : (ordered.flatMap fun signed => getCommitteeIndices
      (signed.message.aggregate.committeeBits (Nat.le_trans (by decide) pq))) = ordered.map key :=
    (List.flatMap_congr fun signed member => named signed (permuted.subset member)).trans
      (List.flatMap_pure_eq_map _ ordered)
  have nodup : (ordered.map key).Nodup := by
    rw [← flat]
    refine (permuted.flatMap_right _).nodup_iff.mpr ?_
    simpa [List.flatMap_map] using distinct
  have sorted : ordered.Pairwise fun a b => decide (key a ≤ key b) = true :=
    List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (fun a b c ab bc => decide_eq_true (UInt64.le_trans (of_decide_eq_true ab)
        (of_decide_eq_true bc)))
      (fun a b => by rcases UInt64.le_total (key a) (key b) with le | le <;> simp [le])
      signedAggregates
  rw [flat]
  exact ((List.pairwise_map.mpr (sorted.imp of_decide_eq_true)).and nodup).imp
    fun ⟨le, ne⟩ => UInt64.lt_of_le_of_ne le ne

open Cryptography.Xmss in
/-- From PQ, an attestation whose statements are readable has readable attesting indices. -/
private theorem attesters_of_statements_pq {config : Config}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {attestation : Attestation preset fork} {statements : Array XMSSAggregateStatement}
    -- The statements of the attestation at `state` are `statements`.
    (stated : getAttestationStatements config state pq attestation = .ok statements) :
    -- Its attesters at `state` are read.
    ∃ attesters, getAttestingIndices config state attestation = .ok attesters := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  by_cases named : getCommitteeIndices (attestation.committeeBits electra) = []
  · exact ⟨[], by unfold getAttestingIndices; rw [ite_eq_left ⟨electra, named⟩]⟩
  obtain ⟨active, shuffled, shuffleOk, statementsOk⟩ :=
    (getAttestationStatements_eq_ok_iff pq named).mp stated
  obtain ⟨-, -, groups, -, -, groupsOk, -⟩ := (attestationStatementsOf_eq_ok_iff pq).mp statementsOk
  refine ⟨sortedSet groups.flatten, ?_⟩
  rw [getAttestingIndices_of_attesterShuffle shuffleOk]
  simp only [attestingIndicesOf, electra, ↓reduceDIte, committeesAttestersOf_of_groups groupsOk,
    bind, Except.bind, pure, Except.pure]

open Cryptography.Xmss in
/-- From PQ, merged proofs of gossip aggregates prove their on-chain aggregate at a second state. -/
theorem onChainAggregate_statements_of_gossip_pq {config : Config} {checks : SignatureChecks}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {signedAggregates ordered : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {common vote stark : BeaconState preset fork}
    -- Every aggregate carries the shared data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Gossip accepts each aggregate at a store whose vote state is `vote`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.voteState config fork checks data.beaconBlockRoot data.target.epoch = .ok vote)
    -- Joining them yields `attestation`.
    (joined : computeOnChainAggregate (Nat.le_trans (by decide) pq)
      (signedAggregates.map (·.message.aggregate)) = .ok (some attestation))
    -- `ordered` is a permutation of `signedAggregates`.
    (permuted : ordered.Perm signedAggregates)
    -- The committees of `ordered` strictly increase.
    (increasing : (ordered.flatMap fun signed =>
      getCommitteeIndices (signed.message.aggregate.committeeBits
        (Nat.le_trans (by decide) pq))).Pairwise (· < ·))
    -- `vote` keeps active validators and mixes from `common`.
    (voteRun : RunKept common vote)
    -- `stark` keeps active validators and mixes from `common`.
    (starkRun : RunKept common stark)
    -- `vote` keeps the signing context of `common`.
    (voteContext : SigningContextKept common vote)
    -- `stark` keeps the signing context of `common`.
    (starkContext : SigningContextKept common stark)
    -- The registry of `vote` holds the keys of its fork.
    (voteKeys : KeysOfFork vote)
    -- The registry of `stark` holds the keys of its fork.
    (starkKeys : KeysOfFork stark)
    -- The slot's epoch is within the seed lookahead of `common`.
    (final : (computeEpochAtSlot preset data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run to `vote` ends before the mix that the seed of that epoch reads is written again.
    (voteInRing : (getCurrentEpoch vote).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run to `stark` ends before the mix that the seed of that epoch reads is written again.
    (starkInRing : (getCurrentEpoch stark).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The aggregates have statements `statements`, one array per aggregate of `ordered`.
    ∃ statements : List (Array XMSSAggregateStatement),
      -- Each aggregate's proof verifies its own statements.
      List.Forall₂ (fun signed own =>
        checks.xmss.verifyAggregates own ⟨(signed.message.proof pq).data⟩ = true) ordered
        statements ∧
      -- Reading statements at `stark` yields their concatenation.
      getAttestationStatements config stark pq attestation =
        .ok (statements.flatMap (·.toList)).toArray ∧
      -- Any sound merge of the ordered proofs verifies the concatenated statements.
      ∀ (merger : XMSSProver) (proof : AttestationProof preset),
        merger.MergeSoundOn checks.xmss →
        getBlockProof merger (ordered.map (·.message.proof pq)).toArray = .ok proof →
        checks.xmss.verifyAggregates (statements.flatMap (·.toList)).toArray ⟨proof.data⟩ =
          true := by
  have fixed := le_activityFixedEpoch_of_final final lookahead
  have nonempty : signedAggregates ≠ [] := by
    obtain ⟨_, perm, -, -, -, -, first, firstHead, -⟩ := computeOnChainAggregate_spec joined
    obtain ⟨signed, member, -⟩ := List.mem_map.mp
      (perm.subset (List.mem_map_of_mem (List.mem_of_mem_head? firstHead)))
    exact List.ne_nil_of_mem member
  obtain ⟨attestationData, -, -, statements, verified, statedVote⟩ :=
    join_at_vote_pq (config := config) (checks := checks) pq sameData accepted joined
      permuted increasing
  refine ⟨statements, verified, getAttestationStatements_of_runKept_pq pq voteRun starkRun
    voteContext starkContext voteKeys starkKeys (by rw [attestationData]; exact final)
    (by rw [attestationData]; exact fixed) (by rw [attestationData]; exact voteInRing)
    (by rw [attestationData]; exact starkInRing) statedVote,
    fun merger proof merges merged => ?_⟩
  -- Pair the statements of each aggregate with its proof, in order.
  have paired : List.Forall₂ (fun own (part : AttestationProof preset) =>
      checks.xmss.verifyAggregates own ⟨part.data⟩ = true) statements
      (ordered.map (·.message.proof pq)) :=
    List.forall₂_map_right_iff.mpr verified.flip
  have lengths := paired.length_eq
  have orderedNonempty : ordered ≠ [] := fun empty =>
    nonempty (List.Perm.eq_nil (empty ▸ permuted.symm))
  have mergedValid := verifyAggregates_of_getBlockProof merges
    (parts := (statements.zip (ordered.map (·.message.proof pq))).toArray)
    (fun ⟨own, part⟩ member => List.forall₂_zip paired (List.mem_toArray.mp member))
    (by simpa [lengths] using orderedNonempty)
    (by simpa [List.map_snd_zip, lengths] using merged)
  have firsts : (statements.zip (ordered.map (·.message.proof pq))).map (·.1) = statements :=
    List.map_fst_zip (Nat.le_of_eq lengths)
  rw [← firsts, List.flatMap_map]
  simpa using mergedValid

/-- From PQ, the on-chain aggregate of gossip-accepted aggregates passes committees at `block`. -/
theorem checkAttestationCommittees_onChainAggregate_of_gossip_pq {config : Config}
    {checks : SignatureChecks}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {common vote block : BeaconState preset fork}
    -- Every aggregate carries the shared data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Gossip accepts each aggregate at a store whose vote state is `vote`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.voteState config fork checks data.beaconBlockRoot data.target.epoch = .ok vote)
    -- The aggregates cover distinct committees.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits (Nat.le_trans (by decide) pq))).Nodup)
    -- Joining them yields `attestation`.
    (joined : computeOnChainAggregate (Nat.le_trans (by decide) pq)
      (signedAggregates.map (·.message.aggregate)) = .ok (some attestation))
    -- `vote` keeps active validators and mixes from `common`.
    (voteRun : RunKept common vote)
    -- `block` keeps active validators and mixes from `common`.
    (blockRun : RunKept common block)
    -- The slot's epoch is within the seed lookahead of `common`.
    (final : (computeEpochAtSlot preset data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run to `vote` ends before the mix that the seed of that epoch reads is written again.
    (voteInRing : (getCurrentEpoch vote).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run to `block` ends before the mix that the seed of that epoch reads is written again.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The joined attestation passes the committee check at `block`.
    checkAttestationCommittees config block attestation = .ok () := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have fixed := le_activityFixedEpoch_of_final final lookahead
  obtain ⟨sorted, sortedPerm, sortedIncreasing⟩ := exists_sorted_pq pq (fun signed member => by
      obtain ⟨_, _, _, _, acceptedOne, voteOk⟩ := accepted signed member
      rw [← sameData signed member] at voteOk
      obtain ⟨-, index, -, -, -, -, -, one, -⟩ := gossip_pq pq acceptedOne voteOk
      exact ⟨index, one⟩) distinct
  obtain ⟨attestationData, slotEpoch, checkedVote, -⟩ :=
    join_at_vote_pq (config := config) (checks := checks) pq sameData accepted joined
      sortedPerm sortedIncreasing
  subst attestationData
  obtain ⟨kept, count⟩ := voteRun.committees_agree (config := config) blockRun final fixed
    voteInRing blockInRing
  exact kept.checkAttestationCommittees electra count slotEpoch checkedVote

/-- From PQ, the attestation step accepts the on-chain aggregate of gossip-accepted aggregates. -/
theorem processAttestation_onChainAggregate_of_gossip_pq {config : Config}
    {checks blockChecks : SignatureChecks}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {common vote block : BeaconState preset fork} {budget scoreBound : Nat} (parentSlot : Slot)
    -- Every aggregate carries the shared data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Gossip accepts each aggregate at a store whose vote state is `vote`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.voteState config fork checks data.beaconBlockRoot data.target.epoch = .ok vote)
    -- The aggregates cover distinct committees.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits (Nat.le_trans (by decide) pq))).Nodup)
    -- Joining them yields `attestation`.
    (joined : computeOnChainAggregate (Nat.le_trans (by decide) pq)
      (signedAggregates.map (·.message.aggregate)) = .ok (some attestation))
    -- `vote` keeps active validators and mixes from `common`.
    (voteRun : RunKept common vote)
    -- `block` keeps active validators and mixes from `common`.
    (blockRun : RunKept common block)
    -- The slot's epoch is within the seed lookahead of `common`.
    (final : (computeEpochAtSlot preset data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run to `vote` ends before the mix that the seed of that epoch reads is written again.
    (voteInRing : (getCurrentEpoch vote).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run to `block` ends before the mix that the seed of that epoch reads is written again.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset data.slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- It reaches the slot before the first slot of the previous epoch.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Adding the historical root window to the block slot fits in 64 bits.
    (slotRoom : block.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The effective balance increment is nonzero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The base reward scaling fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- `block` is within the budget `budget` and the score bound `scoreBound`.
    (holds : WithinBudget budget scoreBound block)
    -- Participation arrays match the validator registry.
    (participation : ParticipationMatches block)
    -- Adding rewards for every validator fits in 64 bits.
    (room : budget + block.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch is the current or previous epoch of `block`.
    (recent : data.target.epoch = getPreviousEpoch block ∨
      data.target.epoch = getCurrentEpoch block)
    -- The block slot is strictly after the attestation slot.
    (past : data.slot.toNat < block.slot.toNat)
    -- The PQ inclusion delay has elapsed.
    (earlyPq : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ block.slot.toNat)
    -- The source matches the justified checkpoint for the target epoch.
    (source : data.source =
      if data.target.epoch = getCurrentEpoch block then block.currentJustifiedCheckpoint
      else block.previousJustifiedCheckpoint)
    -- A same-slot vote has index 0.
    (payloadIndex : isAttestationSameSlot block data = .ok true → data.index = 0)
    -- Pending payments have room for the validators that may weigh them.
    (paid : PaymentRoom block)
    -- The proposer of `block`'s slot is in its validator registry.
    (proposer : ∃ index, getBeaconProposerIndex block = .ok index ∧
      index.toNat < block.validators.data.size) :
    -- The step with any checks `blockChecks` accepts `attestation` at `block`, giving `after`.
    ∃ after, processAttestation config blockChecks block parentSlot attestation = .ok after ∧
      -- For every attester of `attestation` when the target root matches, the target flag is set.
      ∀ attesters, getAttestingIndices config block attestation = .ok attesters →
        getBlockRoot block data.target.epoch = .ok data.target.root →
        ∀ attester ∈ attesters, TargetFlagAt (recentParticipation after
          (Nat.le_trans (by decide) pq) (data.target.epoch == getCurrentEpoch block))
          attester.toNat := by
  have fixed := le_activityFixedEpoch_of_final final lookahead
  obtain ⟨sorted, sortedPerm, sortedIncreasing⟩ := exists_sorted_pq pq (fun signed member => by
      obtain ⟨_, _, _, _, acceptedOne, voteOk⟩ := accepted signed member
      rw [← sameData signed member] at voteOk
      obtain ⟨-, index, -, -, -, -, -, one, -⟩ := gossip_pq pq acceptedOne voteOk
      exact ⟨index, one⟩) distinct
  obtain ⟨attestationData, slotEpoch, -, statements, -, statedVote⟩ :=
    join_at_vote_pq (config := config) (checks := checks) pq sameData accepted joined
      sortedPerm sortedIncreasing
  have committees := checkAttestationCommittees_onChainAggregate_of_gossip_pq pq sameData accepted
    distinct joined voteRun blockRun final lookahead voteInRing blockInRing
  subst attestationData
  -- The attesters read at `vote` are those at `common`, and so those at `block`.
  obtain ⟨attesters, attestersVote⟩ := attesters_of_statements_pq pq statedVote
  have attestersOk : getAttestingIndices config block attestation = .ok attesters := by
    rw [blockRun.getAttestingIndices_eq final fixed blockInRing,
      ← voteRun.getAttestingIndices_eq final fixed voteInRing]
    exact attestersVote
  exact processAttestation_exists_ok (Nat.le_trans (by decide) pq) parentSlot roots
    (fun _ => gloasRoots) slotRoom increment scaled holds participation room recent slotEpoch past
    (fun before => absurd pq (Nat.not_le_of_lt before)) (fun _ => earlyPq)
    (fun dencun => absurd (Nat.le_trans (by decide : Fork.dencun ≤ Fork.pq) pq)
      (Nat.not_le_of_lt dencun))
    committees source (fun _ => payloadIndex) paid
    (fun before => absurd pq (Nat.not_le_of_lt before)) (fun _ => ⟨attesters, attestersOk⟩)
    proposer

end EthLib.Consensus
