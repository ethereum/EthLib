module

public import EthLib.Consensus.Proofs.HonestAttestations
public import EthLib.Consensus.Proofs.HonestProposer
import EthLib.Base.Proofs.Forall2
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect

/-!
# Proofs: the honest aggregate of a slot is accepted, and flags its honest members

The honest aggregate of a slot covers each committee of the slot that has an honest member.

From Electra, the attestation step of a block in the inclusion window accepts it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config} {state : BeaconState preset fork}

/-- The committees of a slot that have an honest member, by their index, in increasing order. -/
def honestCommittees (config : Config) (state : BeaconState preset fork)
    (honest : Finset ValidatorIndex) (slot : Slot) : Except AccessorError (List CommitteeIndex) :=
      do
  let count := (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat
  let committees ← (List.range count).mapM fun position =>
    getBeaconCommittee config state slot position.toUInt64
  return (((List.range count).zip committees).filter fun pair =>
    !(honestSigners honest pair.2).isEmpty).map (·.1.toUInt64)

/-- From Electra: the honest aggregate of a slot, one attestation over its committees.

From Electra an attestation in a block may cover several committees of one slot, as [EIP-7549] says.

It assumes that every honest member of the slot votes for the same data.

It also assumes that the aggregate of each committee reaches the proposer in time.

Before PQ, it is not built when the joined signature is the point at infinity.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
-/
def honestSlotAggregate (electra : .pectra ≤ fork) (config : Config)
    (state : BeaconState preset fork) (honest : Finset ValidatorIndex)
    (key : ValidatorIndex → Signatures.SecretKey) (prover : XMSSProver)
    (xmssKey : ValidatorIndex → Since .pq fork Bytes32)
    (xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64)
    (data : AttestationData) :
    Except ProposerError (Attestation preset fork) := do
  -- It covers each committee of the slot of the data that has an honest member.
  let committees ← (honestCommittees config state honest data.slot).mapError .accessor
  -- It is built from the honest attestation of each of them.
  let aggregates ← (committees.mapM
    (honestAttestation config state honest key prover xmssKey xmssLeaf data)).mapError .duty
  -- They are joined as an honest proposer joins them.
  --
  -- At the point at infinity there is no aggregate.
  let some attestation ← computeOnChainAggregate electra aggregates
    | throw (.duty .aggregateAtInfinity)
  return attestation

/-! ## Bits that follow the honest members of committees -/

/-- Bits that hold one bit per member of a committee, set when it is honest, give its attesters.

The attesters are then the honest signers of the committee. -/
private theorem committeeAttesters_honest {honest : Finset ValidatorIndex}
    {committee : Array ValidatorIndex} {bits : Array Bool} {before after : List Bool}
    (split : bits.toList = before ++ ((List.ofFn fun seat : Fin committee.size =>
      decide (committee[seat] ∈ honest)) ++ after)) :
    ∃ attesters, committeeAttesters bits before.length committee = .ok attesters ∧
      ∀ index, index ∈ attesters ↔ index ∈ honestSigners honest committee := by
  have sized : before.length + committee.size ≤ bits.size := by
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.length_append, List.length_ofFn] at lengths
    omega
  have read : ∀ seat (inside : seat < committee.size),
      bits.getD (before.length + seat) false = decide (committee[seat] ∈ honest) := by
    intro seat inside
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, split,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using inside)]
    simp [inside]
  obtain ⟨attesters, computed⟩ :
      ∃ attesters, committeeAttesters bits before.length committee = .ok attesters := by
    unfold committeeAttesters
    rw [ite_eq_right (by omega)]
    exact ⟨_, rfl⟩
  refine ⟨attesters, computed, fun index => ?_⟩
  rw [mem_committeeAttesters_iff computed, mem_honestSigners]
  constructor
  · rintro ⟨seat, inside, rfl, set⟩
    rw [read seat inside, decide_eq_true_iff] at set
    exact ⟨Array.getElem_mem inside, set⟩
  · rintro ⟨member, honestMember⟩
    obtain ⟨seat, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    exact ⟨seat, inside, rfl, by rw [read seat inside, decide_eq_true_iff]; exact honestMember⟩

/-- From Electra, committees of a slot with honest members, and bits for those members, pass. -/
private theorem attestationCommitteesSize_honest
    -- The registry holds at most the number of validators that the preset allows.
    (within : state.RegistryWithinLimit)
    {honest : Finset ValidatorIndex} {data : AttestationData}
    -- The target epoch of the data is the epoch of its slot.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot) {bits : Array Bool}
    -- Some committees, each with its position.
    (selected : List (Nat × Array ValidatorIndex))
    -- Each position is below the count of the slot.
    (good : ∀ pair ∈ selected,
      pair.1 < (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat ∧
        -- The committee is read at its position.
        getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2 ∧
        -- The committee has an honest member.
        honestSigners honest pair.2 ≠ [])
    {before : List Bool}
    -- From the offset, the bits give each committee in turn one bit per member, set when honest.
    (split : bits.toList = before ++ selected.flatMap fun pair =>
      List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) :
    -- The total size of the committees, from the offset, is the size of the bits.
    attestationCommitteesSize config state data bits fork (selected.map (·.1.toUInt64))
      before.length = .ok bits.size := by
  induction selected generalizing before with
  | nil =>
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.flatMap_nil, List.append_nil] at lengths
    rw [List.map_nil, attestationCommitteesSize_nil, lengths]
  | cons pair rest ih =>
    obtain ⟨below, committeeOk, someHonest⟩ := good pair List.mem_cons_self
    rw [List.flatMap_cons, ← List.append_assoc] at split
    obtain ⟨attesters, attestersOk, members⟩ :=
      committeeAttesters_honest (List.append_assoc _ _ _ ▸ split)
    have someAttester : attesters ≠ [] := by
      obtain ⟨index, member⟩ := List.exists_mem_of_ne_nil _ someHonest
      exact List.ne_nil_of_mem ((members index).mpr member)
    have rest' := ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    rw [List.length_append, List.length_ofFn] at rest'
    rw [List.map_cons, attestationCommitteesSize_cons,
      getCommitteeCountPerSlotChecked_of_within within, slotEpoch, committeeOk]
    simp only [liftAccessor, mapError_ok_bind, ensure, Uint64.toUInt64_lt_of_lt below, ↓reduceIte,
      ok_bind, attestersOk, ne_eq, someAttester, not_false_eq_true, rest']

/-- From Electra, bits for the honest members of committees of a slot show those members. -/
private theorem committeesAttestersOf_honest {honest : Finset ValidatorIndex} {slot : Slot}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- The shuffle of the epoch of the slot has a value.
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    -- Some committees, each with its position.
    {bits : Array Bool} (selected : List (Nat × Array ValidatorIndex))
    -- Each committee is read at its position.
    (good : ∀ pair ∈ selected, getBeaconCommittee config state slot pair.1.toUInt64 = .ok pair.2)
    {before : List Bool}
    -- From the offset, the bits give each committee in turn one bit per member, set when honest.
    (split : bits.toList = before ++ selected.flatMap fun pair =>
      List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) :
    -- The attesters of the committees, from the offset, have a value.
    ∃ attesters, committeesAttestersOf preset slot bits
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)) active shuffled
        (selected.map (·.1.toUInt64)) before.length = .ok attesters ∧
      -- They are the honest members of the committees.
      ∀ index, index ∈ attesters ↔ ∃ pair ∈ selected, index ∈ honestSigners honest pair.2 := by
  induction selected generalizing before with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons pair rest ih =>
    rw [List.flatMap_cons, ← List.append_assoc] at split
    obtain ⟨here, hereOk, members⟩ :=
      committeeAttesters_honest (List.append_assoc _ _ _ ▸ split)
    obtain ⟨there, thereOk, others⟩ :=
      ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    rw [List.length_append, List.length_ofFn] at thereOk
    refine ⟨here ++ there, ?_, fun index => ?_⟩
    · rw [List.map_cons, committeesAttestersOf_cons_of_attesterShuffle shuffleOk,
        good pair List.mem_cons_self]
      simp only [bind, Except.bind, hereOk, thereOk, pure, Except.pure]
    · rw [List.mem_append, members, others]
      simp only [List.mem_cons, exists_eq_or_imp]

/-! ## The committee bits of the aggregate -/

/-- From Electra, committee bits that mark strictly increasing positions name those positions. -/
private theorem getCommitteeIndices_ofFn_contains {count : UInt64} {positions : List Nat}
    (increasing : positions.Pairwise (· < ·))
    (inside : ∀ position ∈ positions, position < count.toNat) :
    getCommitteeIndices (⟨Vector.ofFn fun index : Fin count.toNat =>
      (positions.map Nat.toUInt64).contains index.val.toUInt64⟩ :
        Serialization.Ssz.Bitvector count.toNat) =
        positions.map Nat.toUInt64 := by
  have small := count.toNat_lt
  unfold getCommitteeIndices
  refine List.Pairwise.eq_of_mem_iff
    (filterMap_zipIdx_increasing _ 0 (by simpa using small.le)).1 ?_ fun index => ?_
  · refine List.pairwise_map.mpr (increasing.imp_of_mem fun first second lt => ?_)
    have below := Nat.lt_trans (inside _ second) small
    exact (UInt64.ofNat_lt_iff_lt (Nat.lt_trans lt below) below).mpr lt
  · simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
      List.mem_zipIdx_iff_getElem?, Prod.exists, Vector.toList_ofFn, List.getElem?_ofFn,
      List.mem_map]
    constructor
    · rintro ⟨bit, position, found, set, rfl⟩
      subst set
      split at found
      · simpa [List.contains_iff_mem] using found.symm
      · cases found
    · rintro ⟨position, member, rfl⟩
      exact ⟨true, position, by simp [inside position member]; exact ⟨position, member, rfl⟩,
        rfl, rfl⟩

/-! ## The on-chain aggregate of aggregates sorted by committee -/

/-- From Electra, aggregates that each name one committee are keyed by that committee. -/
private theorem mapM_committeeOfAggregate {electra : .pectra ≤ fork} {keys : List CommitteeIndex}
    {aggregates : List (Attestation preset fork)}
    (named : List.Forall₂ (fun key aggregate =>
      getCommitteeIndices (aggregate.committeeBits electra) = [key]) keys aggregates) :
    aggregates.mapM (committeeOfAggregate electra) = .ok (keys.zip aggregates) := by
  induction named with
  | nil => rfl
  | cons head _ ih =>
    rw [List.mapM_cons, committeeOfAggregate, head, List.head?_cons]
    simp only [ih, List.zip_cons_cons]
    rfl

/-- Keys in order give pairs in the order of their keys. -/
private theorem pairwise_zip_keys {keys : List CommitteeIndex}
    {aggregates : List (Attestation preset fork)} (ordered : keys.Pairwise (· ≤ ·)) :
    (keys.zip aggregates).Pairwise fun a b => decide (a.1 ≤ b.1) = true := by
  simpa only [decide_eq_true_eq] using pairwise_zip_of_pairwise ordered aggregates

/-- Keys zipped with as many aggregates, then mapped on the aggregates, map the aggregates. -/
private theorem map_zip_snd {β : Type} {keys : List CommitteeIndex}
    {aggregates : List (Attestation preset fork)} (lengths : keys.length = aggregates.length)
    (f : Attestation preset fork → β) :
    (keys.zip aggregates).map (fun pair => f pair.2) = aggregates.map f := by
  simpa [List.map_map, Function.comp_def] using
    congrArg (List.map f) (List.map_snd_zip (l₁ := keys) (l₂ := aggregates) lengths.ge)

/-- From Electra, the on-chain aggregate of aggregates whose committees are in order. -/
private theorem computeOnChainAggregate_of_ordered
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {keys : List CommitteeIndex} {aggregates : List (Attestation preset fork)}
    {attestation : Attestation preset fork}
    -- Each aggregate names exactly one committee, its entry of `keys`.
    (named : List.Forall₂ (fun key aggregate =>
      getCommitteeIndices (aggregate.committeeBits electra) = [key]) keys aggregates)
    -- The keys are in order.
    (ordered : keys.Pairwise (· ≤ ·))
    -- The on-chain aggregate of the aggregates is `attestation`.
    (joined : computeOnChainAggregate electra aggregates = .ok (some attestation)) :
    -- The bits are those of the aggregates in turn.
    attestation.aggregationBits.bits =
        (aggregates.map (·.aggregationBits.bits)).foldl (· ++ ·) #[] ∧
      -- The signature is the aggregate of their signatures.
      (∀ before : fork < .pq, Signatures.aggregate (aggregates.map (·.signature before)).toArray =
        .ok (attestation.signature before)) ∧
      -- The data is that of one of them.
      (∃ first ∈ aggregates, attestation.data = first.data) ∧
      -- The committee bits mark their committees.
      attestation.committeeBits electra =
        ⟨Vector.ofFn fun index : Fin (maxCommitteesPerSlot preset fork).toNat =>
          keys.contains index.val.toUInt64⟩ := by
  have lengths := named.length_eq
  unfold computeOnChainAggregate at joined
  rw [mapM_committeeOfAggregate named, ok_bind,
    List.mergeSort_of_pairwise (pairwise_zip_keys ordered)] at joined
  simp only [List.map_fst_zip lengths.le] at joined
  rw [map_zip_snd lengths (·.aggregationBits.bits)] at joined
  split at joined
  · rename_i first headed
    have chosen := (List.of_mem_zip (List.mem_of_head? headed)).2
    split at joined
    · by_cases before : fork < .pq
      · -- Before PQ the signature is the aggregate of theirs.
        simp only [before, ↓reduceDIte] at joined
        rw [map_zip_snd lengths (·.signature before)] at joined
        obtain ⟨aggregate, signed, joined⟩ := bind_ok_iff.mp joined
        simp only [pure, Except.pure, bind, Except.bind] at joined
        split at joined
        · rename_i signature mapped
          simp only [Except.ok.injEq, Option.some.injEq] at joined
          subst joined
          cases aggregate with
          | none => cases mapped
          | some joint =>
          obtain rfl := Option.some.inj mapped
          exact ⟨rfl, fun _ => (blsAggregateSignatures_eq_ok_some_iff.mp
            (mapError_ok_iff.mp signed)).1, ⟨first.2, chosen, rfl⟩, rfl⟩
        · cases joined
      · -- From PQ there is no signature.
        simp only [before, ↓reduceDIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
          Option.some.injEq] at joined
        subst joined
        exact ⟨rfl, fun pq => absurd pq before, ⟨first.2, chosen, rfl⟩, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at joined
  · simp [throw, throwThe, MonadExceptOf.throw] at joined

/-- From Electra, aggregates whose committees are in order join on chain. -/
private theorem computeOnChainAggregate_exists_ok
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {keys : List CommitteeIndex} {aggregates : List (Attestation preset fork)}
    -- Each aggregate names exactly one committee, its entry of `keys`.
    (named : List.Forall₂ (fun key aggregate =>
      getCommitteeIndices (aggregate.committeeBits electra) = [key]) keys aggregates)
    -- The keys are in order.
    (ordered : keys.Pairwise (· ≤ ·))
    -- There is at least one aggregate.
    (nonempty : aggregates ≠ [])
    -- Their bits together fit those of an attestation.
    (fits : ((aggregates.map (·.aggregationBits.bits)).foldl (· ++ ·) #[]).size ≤
      maxAttesters preset fork)
    -- Their signatures aggregate, and not to the point at infinity.
    (signed : ∀ bls : fork < .pq, ∃ signature,
      Signatures.aggregate (aggregates.map (·.signature bls)).toArray = .ok signature ∧
        signature ≠ Signatures.G2_POINT_AT_INFINITY) :
    -- The on-chain aggregate of the aggregates is some attestation.
    ∃ attestation, computeOnChainAggregate electra aggregates = .ok (some attestation) := by
  have lengths := named.length_eq
  obtain ⟨first, headed⟩ : ∃ first, (keys.zip aggregates).head? = some first := by
    cases keys with
    | nil => exact absurd (List.length_eq_zero_iff.mp lengths.symm) nonempty
    | cons key rest =>
      cases aggregates with
      | nil => exact absurd rfl nonempty
      | cons aggregate others => exact ⟨_, rfl⟩
  unfold computeOnChainAggregate
  rw [mapM_committeeOfAggregate named, ok_bind,
    List.mergeSort_of_pairwise (pairwise_zip_keys ordered)]
  by_cases bls : fork < .pq
  · -- Before PQ the signatures aggregate, away from the point at infinity.
    obtain ⟨signature, signedOk, apart⟩ := signed bls
    have signedOk : blsAggregateSignatures (aggregates.map (·.signature bls)).toArray =
        .ok (some signature) := blsAggregateSignatures_eq_ok_some_iff.mpr ⟨signedOk, apart⟩
    simp only [List.map_fst_zip lengths.le, bls, ↓reduceDIte]
    rw [map_zip_snd lengths (·.aggregationBits.bits), map_zip_snd lengths (·.signature bls),
      headed]
    dsimp only
    rw [dite_eq_left fits, signedOk]
    exact ⟨_, rfl⟩
  · -- From PQ there is no signature to join.
    simp only [List.map_fst_zip lengths.le, bls, ↓reduceDIte]
    rw [map_zip_snd lengths (·.aggregationBits.bits), headed]
    dsimp only
    rw [dite_eq_left fits]
    exact ⟨_, rfl⟩

/-! ## The committees of a slot with an honest member -/

/-- Dropping the entries that give no element does not change a flat map. -/
private theorem flatMap_filter_nonempty {α β : Type} (f : α → List β) (l : List α) :
    (l.filter fun x => !(f x).isEmpty).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.filter_cons, List.flatMap_cons]
    cases empty : (f x).isEmpty
    · simp [ih]
    · simp [List.isEmpty_iff.mp empty, ih]

/-- The committees of a slot with an honest member, each with its position. -/
private theorem selected_spec {honest : Finset ValidatorIndex} {slot : Slot} {count : Nat}
    -- The committees of the slot, `count` of them.
    {committees : List (Array ValidatorIndex)} (lengths : committees.length = count)
    -- Each committee is read at its position.
    (each : ∀ (position : Nat) (below : position < committees.length),
      getBeaconCommittee config state slot position.toUInt64 = .ok committees[position]) :
    -- Each selected committee is read at its position, below the count, and has an honest member.
    (∀ pair ∈ ((List.range count).zip committees).filter
        (fun pair => !(honestSigners honest pair.2).isEmpty),
      pair.1 < count ∧ getBeaconCommittee config state slot pair.1.toUInt64 = .ok pair.2 ∧
        honestSigners honest pair.2 ≠ []) ∧
    -- Their positions increase strictly.
    ((((List.range count).zip committees).filter
        (fun pair => !(honestSigners honest pair.2).isEmpty)).map (·.1)).Pairwise (· < ·) ∧
    -- Their honest signers are those of all the committees.
    (((List.range count).zip committees).filter
        (fun pair => !(honestSigners honest pair.2).isEmpty)).flatMap
      (fun pair => honestSigners honest pair.2) = committees.flatMap (honestSigners honest) ∧
    -- They are some of the committees, in order.
    ((((List.range count).zip committees).filter
        (fun pair => !(honestSigners honest pair.2).isEmpty)).map (·.2)).Sublist committees := by
  have firsts : ((List.range count).zip committees).map (·.1) = List.range count :=
    List.map_fst_zip (by simp [lengths])
  have seconds : ((List.range count).zip committees).map (·.2) = committees :=
    List.map_snd_zip (by simp [lengths])
  refine ⟨fun pair member => ?_, ?_, ?_, ?_⟩
  · obtain ⟨zipped, kept⟩ := List.mem_filter.mp member
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem zipped
    simp only [List.length_zip, List.length_range, lengths, Nat.min_self] at inside
    simp only [List.getElem_zip, List.getElem_range]
    refine ⟨inside, each i (by omega), ?_⟩
    simpa [List.getElem_zip] using kept
  · have sub := (List.filter_sublist (p := fun pair : Nat × Array ValidatorIndex =>
      !(honestSigners honest pair.2).isEmpty) (l := (List.range count).zip committees)).map
        (·.1)
    rw [firsts] at sub
    exact List.pairwise_lt_range.sublist sub
  · rw [flatMap_filter_nonempty (fun pair : Nat × Array ValidatorIndex =>
      honestSigners honest pair.2), List.flatMap, List.flatMap]
    conv_rhs => rw [← seconds, List.map_map]
    rfl
  · have sub := (List.filter_sublist (p := fun pair : Nat × Array ValidatorIndex =>
      !(honestSigners honest pair.2).isEmpty) (l := (List.range count).zip committees)).map
        (·.2)
    rwa [seconds] at sub

/-- The honest signers of committees are some of their members, in order. -/
private theorem flatMap_honestSigners_sublist (honest : Finset ValidatorIndex)
    (committees : List (Array ValidatorIndex)) :
    (committees.flatMap (honestSigners honest)).Sublist (committees.flatMap Array.toList) := by
  induction committees with
  | nil => exact List.Sublist.slnil
  | cons committee rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact ((List.dedup_sublist _).trans List.filter_sublist).append ih

/-! ## The honest attestations of the committees -/

/-- From Electra, the honest attestations of committees read at their positions. -/
private theorem honestAttestations_spec
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The honest validators, the secret key of each validator, and the data.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {domain : Domain} {root : Root}
    -- The domain of attesters at the target epoch is `domain`.
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    -- The signing root of the data under that domain is `root`.
    (rooted : computeSigningRoot data domain = .ok root)
    {selected : List (Nat × Array ValidatorIndex)}
    {aggregates : List (Attestation preset fork)}
    -- Each committee is read at its position.
    (good : ∀ pair ∈ selected, getBeaconCommittee config state data.slot pair.1.toUInt64 =
      .ok pair.2)
    -- The aggregates are the honest attestations of the committees, in turn.
    (made : List.Forall₂ (fun pair aggregate =>
      honestAttestation config state honest key prover xmssKey xmssLeaf data pair.1.toUInt64
        = .ok aggregate)
        selected aggregates) :
    -- Each aggregate names its committee alone.
    List.Forall₂ (fun key aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra) = [key])
      (selected.map (·.1.toUInt64)) aggregates ∧
    -- Each aggregate holds the data.
    (∀ aggregate ∈ aggregates, aggregate.data = data) ∧
    -- Its bits are one per member of its committee, set when that member is honest.
    aggregates.map (·.aggregationBits.bits) = selected.map (fun pair =>
      Array.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) ∧
    -- Its signature aggregates the signatures of the root by the honest signers of its committee.
    ∀ before : fork < .pq, List.Forall₂ (fun keys joint => ∃ signatures,
        List.Forall₂ (fun secret signature =>
          Signatures.sign secret (Base.bytesOfVector root) = .ok signature) keys signatures ∧
        Signatures.aggregate signatures.toArray = .ok joint)
      (selected.map fun pair => (honestSigners honest pair.2).map key)
      (aggregates.map (·.signature before)) := by
  -- Each honest attestation is described by its committee, which is the one read at its position.
  have described : List.Forall₂ (fun pair aggregate =>
      getCommitteeIndices (aggregate.committeeBits electra) = [pair.1.toUInt64] ∧
      aggregate.data = data ∧
      aggregate.aggregationBits.bits =
        Array.ofFn (fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) ∧
      ∃ signatures, List.Forall₂ (fun secret signature =>
          Signatures.sign secret (Base.bytesOfVector root) = .ok signature)
        ((honestSigners honest pair.2).map key) signatures ∧
        ∀ before : fork < .pq,
          Signatures.aggregate signatures.toArray = .ok (aggregate.signature before))
      selected aggregates := by
    refine ((List.forall₂_and_left _ _).mpr ⟨good, made⟩).imp fun pair aggregate facts => ?_
    obtain ⟨committeeOk, built⟩ := facts
    obtain ⟨committee, otherOk, named, sameData, bits, signatures, signed, aggregated⟩ :=
      honestAttestation_spec electra built
    rw [committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    refine ⟨named, sameData, bits, signatures, ?_, aggregated⟩
    rw [List.forall₂_map_left_iff]
    exact signed.imp fun _ _ one => sign_of_getAttestationSignature domained rooted one
  refine ⟨List.forall₂_map_left_iff.mpr (described.imp fun _ _ facts => facts.1),
    fun aggregate member => ?_, ?_, ?_⟩
  · obtain ⟨pair, -, facts⟩ := exists_mem_of_forall₂ described.flip member
    exact facts.2.1
  · have same : List.Forall₂ (· = ·) (aggregates.map (·.aggregationBits.bits))
        (selected.map (fun pair =>
          Array.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest))) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact described.flip.imp fun _ _ facts => facts.2.2.1
    rwa [List.forall₂_eq_eq_eq] at same
  · intro before
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact described.imp fun _ _ facts =>
      let ⟨signatures, signed, aggregated⟩ := facts.2.2.2
      ⟨signatures, signed, aggregated before⟩

/-- The committees of a slot with an honest member, by index, from the committees of the slot. -/
private theorem honestCommittees_eq {honest : Finset ValidatorIndex} {slot : Slot}
    {committees : List (Array ValidatorIndex)}
    -- The committees of the slot, read at each position below the count, are `committees`.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).mapM
      (fun position => getBeaconCommittee config state slot position.toUInt64) = .ok committees) :
    -- The committees with an honest member are given by their positions among `committees`.
    honestCommittees config state honest slot = .ok ((((List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).zip
      committees).filter fun pair => !(honestSigners honest pair.2).isEmpty).map
        (·.1.toUInt64)) := by
  unfold honestCommittees
  dsimp only
  rw [committeesOk]
  rfl

/-- The committees of a slot are each read at their position. -/
private theorem committees_each {slot : Slot} {count : Nat}
    {committees : List (Array ValidatorIndex)}
    (committeesOk : (List.range count).mapM
      (fun position => getBeaconCommittee config state slot position.toUInt64) = .ok committees) :
    committees.length = count ∧ ∀ (position : Nat) (below : position < committees.length),
      getBeaconCommittee config state slot position.toUInt64 = .ok committees[position] := by
  obtain ⟨lengths, each⟩ := mapM_eq_ok_iff.mp committeesOk
  rw [List.length_range] at lengths
  refine ⟨lengths, fun position below => ?_⟩
  have read := each position (by rw [List.length_range]; omega)
  rwa [List.getElem_range] at read

/-- The committees of a slot with an honest member, each with its position, as they are selected. -/
private theorem selected_exists {honest : Finset ValidatorIndex} {slot : Slot}
    {committees : List (Array ValidatorIndex)}
    -- The committees of the slot, read at each position below the count, are `committees`.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).mapM
      (fun position => getBeaconCommittee config state slot position.toUInt64) = .ok committees) :
    -- The committees with an honest member, each with its position, are some `selected`.
    ∃ selected : List (Nat × Array ValidatorIndex),
      honestCommittees config state honest slot = .ok (selected.map (·.1.toUInt64)) ∧
      -- Each is read at its position, below the count, and has an honest member.
      (∀ pair ∈ selected,
        pair.1 < (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat ∧
        getBeaconCommittee config state slot pair.1.toUInt64 = .ok pair.2 ∧
        honestSigners honest pair.2 ≠ []) ∧
      -- Their positions increase strictly.
      (selected.map (·.1)).Pairwise (· < ·) ∧
      -- Their positions, as 64-bit indices, are in order.
      (selected.map (·.1.toUInt64)).Pairwise (· ≤ ·) ∧
      -- Their honest signers are those of all the committees.
      selected.flatMap (fun pair => honestSigners honest pair.2) =
        committees.flatMap (honestSigners honest) ∧
      -- They are some of the committees, in order.
      (selected.map (·.2)).Sublist committees := by
  obtain ⟨lengths, each⟩ := committees_each committeesOk
  obtain ⟨good, increasing, flat, sub⟩ := selected_spec (honest := honest) lengths each
  refine ⟨_, honestCommittees_eq committeesOk, good, increasing, ?_, flat, sub⟩
  -- The positions are below a 64-bit count, so their indices keep their order.
  refine List.pairwise_map.mpr ((List.pairwise_map.mp increasing).imp_of_mem
    fun first second lt => ?_)
  have below := Nat.lt_trans (good _ second).1 (UInt64.toNat_lt _)
  exact UInt64.le_of_lt ((UInt64.ofNat_lt_iff_lt (Nat.lt_trans lt below) below).mpr lt)

/-- The count of committees of a slot is at most the largest number, when that is positive.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem toNat_getCommitteeCountPerSlot_le (valid : config.CommitteeCountsValid preset)
    (state : BeaconState preset fork) (epoch : Epoch)
    (positive : 0 < maxCommitteesPerSlot preset fork) :
    (getCommitteeCountPerSlot config state epoch).toNat ≤
      (maxCommitteesPerSlot preset fork).toNat := by
  have bounded := getCommitteeCountPerSlot_le valid state epoch
  simp only [max, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at bounded positive ⊢
  split at bounded <;> simp_all

/-- A committee at an index below the count is one of the committees read in turn. -/
theorem mem_of_mapM_getBeaconCommittee {slot : Slot} {count : Nat}
    {committees : List (Array ValidatorIndex)}
    -- The committees read at each position below `count` are `committees`.
    (committeesOk : (List.range count).mapM
      (fun position => getBeaconCommittee config state slot position.toUInt64) = .ok committees)
    {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    -- The index is below `count`.
    (below : committeeIndex.toNat < count)
    -- The committee at the index is `committee`.
    (committeeOk : getBeaconCommittee config state slot committeeIndex = .ok committee) :
    -- That committee is one of `committees`.
    committee ∈ committees := by
  obtain ⟨lengths, each⟩ := mapM_eq_ok_iff.mp committeesOk
  rw [List.length_range] at lengths
  have read := each committeeIndex.toNat (by rw [List.length_range]; exact below)
  simp only [List.getElem_range, Nat.toUInt64_eq, UInt64.ofNat_toNat] at read
  rw [committeeOk, Except.ok.injEq] at read
  rw [read]
  exact List.getElem_mem _

/-- From Electra, the committees of the slot of a built honest aggregate have values. -/
theorem committees_of_honestSlotAggregate (electra : .pectra ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {attestation : Attestation preset fork}
    (built : honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data
      = .ok attestation) :
    ∃ committees, (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees := by
  unfold honestSlotAggregate at built
  obtain ⟨keys, keysOk, -⟩ := bind_ok_iff.mp built
  unfold honestCommittees at keysOk
  obtain ⟨committees, committeesOk, -⟩ := bind_ok_iff.mp (mapError_ok_iff.mp keysOk)
  exact ⟨committees, committeesOk⟩

/-- From Electra, the honest attestations of the committees of a slot are built, ready to join.

The committees must have values.

Before PQ they join once the honest signatures of the slot are apart. -/
private theorem honestSlotAggregate_exists_ok_core (valid : config.CommitteeCountsValid preset)
    (electra : .pectra ≤ fork)
    (positive : 0 < maxCommitteesPerSlot preset fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committees : List (Array ValidatorIndex)}
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees)
    (fits : (committees.map Array.size).sum ≤ maxAttesters preset fork)
    (someHonest : ∃ committee ∈ committees, honestSigners honest committee ≠ [])
    (committeesApart : fork < .pq → ∀ committee ∈ committees, honestSigners honest committee ≠ [] →
      ∀ domain root,
        getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
        computeSigningRoot data domain = .ok root →
          Signatures.Apart ((honestSigners honest committee).map key) (Base.bytesOfVector root))
 :
    ∃ aggregates : List (Attestation preset fork),
      (∀ attestation, computeOnChainAggregate electra aggregates = .ok (some attestation) →
        honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data
          = .ok attestation) ∧
      (∃ keys : List CommitteeIndex, List.Forall₂ (fun key aggregate =>
          getCommitteeIndices (aggregate.committeeBits electra) = [key]) keys aggregates ∧
        keys.Pairwise (· ≤ ·)) ∧
      aggregates ≠ [] ∧
      ((aggregates.map (·.aggregationBits.bits)).foldl (· ++ ·) #[]).size ≤
        maxAttesters preset fork ∧
      ∀ before : fork < .pq, (∀ domain root,
        getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
        computeSigningRoot data domain = .ok root →
          Signatures.Apart ((committees.flatMap (honestSigners honest)).map key)
            (Base.bytesOfVector root)) →
        ∃ signature,
          Signatures.aggregate (aggregates.map (·.signature before)).toArray = .ok signature ∧
            signature ≠ Signatures.G2_POINT_AT_INFINITY := by
  -- The count of committees of a slot is at most the largest number, which is positive.
  have countBelow := toNat_getCommitteeCountPerSlot_le valid state
    (computeEpochAtSlot preset data.slot) positive
  obtain ⟨selected, covered, good, -, ordered, flat, sub⟩ :=
    selected_exists (honest := honest) committeesOk
  -- A selected committee is one of the slot, so it fits the bits of an attestation.
  have within : ∀ pair ∈ selected, pair.2 ∈ committees := fun pair member =>
    sub.subset (List.mem_map_of_mem member)
  have sized : ∀ pair ∈ selected, pair.2.size ≤ (committees.map Array.size).sum :=
    fun pair member => List.le_sum_of_mem (List.mem_map_of_mem (within pair member))
  -- Each selected committee has an honest attestation.
  obtain ⟨aggregates, aggregatesOk⟩ := mapM_exists_ok
    (f := honestAttestation config state honest key prover xmssKey xmssLeaf data)
    (xs := selected.map (·.1.toUInt64))
    fun committeeIndex member => by
      obtain ⟨pair, kept, rfl⟩ := List.mem_map.mp member
      obtain ⟨below, committeeOk, someSigner⟩ := good pair kept
      exact honestAttestation_exists_ok (fun before => absurd electra before) committeeOk
        ((sized pair kept).trans fits)
        (fun _ => Uint64.toUInt64_lt_of_lt (Nat.lt_of_lt_of_le below countBelow))
        someSigner (fun before => committeesApart before pair.2 (within pair kept) someSigner)
  have made := List.forall₂_map_left_iff.mp (List.mapM_eq_ok_iff_forall₂.mp aggregatesOk)
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  obtain ⟨named, -, bitsEq, joined⟩ := honestAttestations_spec electra domained rooted
    (fun pair member => (good pair member).2.1) made
  -- Some committee has an honest member, so some committee is selected.
  have someSelected : selected ≠ [] := by
    obtain ⟨committee, member, someSigner⟩ := someHonest
    obtain ⟨signer, signerMember⟩ := List.exists_mem_of_ne_nil _ someSigner
    intro empty
    have joinedMember : signer ∈ committees.flatMap (honestSigners honest) :=
      List.mem_flatMap.mpr ⟨committee, member, signerMember⟩
    rw [← flat, empty] at joinedMember
    simp at joinedMember
  have nonempty : aggregates ≠ [] := by
    intro empty
    subst empty
    exact someSelected (List.forall₂_nil_right_iff.mp made)
  -- The bits of the aggregates are those of the selected committees, which fit.
  have bitsFit : ((aggregates.map (·.aggregationBits.bits)).foldl (· ++ ·) #[]).size ≤
      maxAttesters preset fork := by
    have total : ((selected.map (·.2)).map Array.size).sum ≤ (committees.map Array.size).sum :=
      (sub.map Array.size).sum_le_sum fun _ _ => Nat.zero_le _
    rw [← Array.length_toList, bitsEq, foldl_append_toList]
    simp only [List.nil_append, List.length_flatMap, Array.toList_ofFn,
      List.length_ofFn]
    simpa [List.map_map, Function.comp_def] using total.trans fits
  -- The keys of the groups are those of the honest members of the slot.
  have flatKeys : (selected.map fun pair => (honestSigners honest pair.2).map key).flatten =
      (committees.flatMap (honestSigners honest)).map key := by
    rw [← flat]
    simp [List.flatMap, List.map_flatten, List.map_map, Function.comp_def]
  refine ⟨aggregates, fun attestation joinedOk => ?_, ⟨_, named, ordered⟩, nonempty, bitsFit,
    fun before slotApart => ?_⟩
  · unfold honestSlotAggregate
    rw [covered, mapError_ok_bind, aggregatesOk, mapError_ok_bind, joinedOk]
    rfl
  · -- Before PQ the signatures join, away from the point at infinity.
    obtain ⟨signature, aggregated⟩ := Signatures.aggregate_of_groups_exists_ok (joined before)
      (by simpa using someSelected)
    have apart := Signatures.aggregate_of_groups_ne_infinity (joined before)
      (flatKeys ▸ slotApart domain root domained rooted)
    exact ⟨signature, aggregated, fun infinity => apart (infinity ▸ aggregated)⟩

/-- From Electra, the honest aggregate of a slot is built when its committees have values. -/
theorem honestSlotAggregate_exists_ok (valid : config.CommitteeCountsValid preset)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (beforePq : fork < .pq)
    -- The largest number of committees of a slot is positive.
    (positive : 0 < maxCommitteesPerSlot preset fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committees : List (Array ValidatorIndex)}
    -- The committees of the slot, read at each position below the count, are `committees`.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees)
    -- The committees of the slot together fit the bits of an attestation.
    (fits : (committees.map Array.size).sum ≤ maxAttesters preset fork)
    -- Some committee of the slot has an honest member.
    (someHonest : ∃ committee ∈ committees, honestSigners honest committee ≠ [])
    -- The honest signatures of the data in a committee do not aggregate to the point at infinity.
    (committeesApart : ∀ committee ∈ committees, honestSigners honest committee ≠ [] →
      ∀ domain root,
        getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
        computeSigningRoot data domain = .ok root →
          Signatures.Apart ((honestSigners honest committee).map key) (Base.bytesOfVector root))
    -- Neither do those of all the honest members of the slot.
    (slotApart : ∀ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
      computeSigningRoot data domain = .ok root →
        Signatures.Apart ((committees.flatMap (honestSigners honest)).map key)
          (Base.bytesOfVector root)) :
    -- The honest aggregate of the slot is built.
    ∃ attestation,
      honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data
        = .ok attestation := by
  obtain ⟨aggregates, finish, ⟨_, named, ordered⟩, nonempty, bitsFit, signs⟩ :=
    honestSlotAggregate_exists_ok_core valid electra positive committeesOk fits someHonest
      (fun _ => committeesApart)
  -- The signers are BLS, so their signatures join.
  obtain ⟨attestation, joinedOk⟩ := computeOnChainAggregate_exists_ok named ordered nonempty
    bitsFit fun _ => signs beforePq slotApart
  exact ⟨attestation, finish attestation joinedOk⟩

/-- From PQ, the honest aggregate of a slot is built.

The committees of the slot have values and one of them has an honest member.

The committees of the slot together fit the bits of an attestation.

It asks nothing of the epoch of the data: the committees are those of its slot.

The honest signers are leanXMSS, so no condition on their signatures is needed. -/
theorem honestSlotAggregate_exists_ok_of_pq_le {state : BeaconState preset fork}
    (valid : config.CommitteeCountsValid preset) (pq : .pq ≤ fork)
    (positive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committees : List (Array ValidatorIndex)}
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees)
    (fits : (committees.map Array.size).sum ≤ maxAttesters preset fork)
    (someHonest : ∃ committee ∈ committees, honestSigners honest committee ≠ []) :
    ∃ attestation,
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover xmssKey
        xmssLeaf data = .ok attestation := by
  obtain ⟨aggregates, finish, ⟨_, named, ordered⟩, nonempty, bitsFit, -⟩ :=
    honestSlotAggregate_exists_ok_core valid (Nat.le_trans (by decide) pq)
      (by simpa only [maxCommitteesPerSlot, pq, ↓reduceIte] using positive) committeesOk
      fits someHonest
      (fun before => absurd pq (Nat.not_le_of_lt before))
  -- The signers are leanXMSS, and an attestation from PQ carries no signature to join.
  obtain ⟨attestation, joinedOk⟩ := computeOnChainAggregate_exists_ok named ordered nonempty
    bitsFit fun before => absurd pq (Nat.not_le_of_lt before)
  exact ⟨attestation, finish attestation joinedOk⟩

/-- From Electra, a built honest aggregate is described by the committees of the slot it covers.

It holds the given data, and covers the committees of the slot with an honest member.

Each covered committee is read at its position, below the count, and has an honest member.

Their honest members are those of all the committees of the slot.

Its committee bits name the covered committees, in order of their positions.

Its bits are one per member of the covered committees in turn, set when that member is honest.

Its signers are the honest members of the committees of the slot.

Before PQ its signature aggregates, per covered committee, the signatures of its honest members.

It covers some committee, and the covered committees are the honest committees of the slot. -/
theorem honestSlotAggregate_spec (electra : .pectra ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committees : List (Array ValidatorIndex)}
    {attestation : Attestation preset fork}
    -- The committees of the slot, read at each position below the count, are `committees`.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees)
    -- The honest aggregate of the slot is `attestation`.
    (built : honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data =
      .ok attestation) :
    -- It holds the data.
    attestation.data = data ∧
      -- It covers some committees of the slot, each with its position.
      ∃ selected : List (Nat × Array ValidatorIndex),
      -- Each is read at its position, below the count, and has an honest member.
      (∀ pair ∈ selected,
        pair.1 < (getCommitteeCountPerSlot config state
          (computeEpochAtSlot preset data.slot)).toNat ∧
        getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2 ∧
        honestSigners honest pair.2 ≠ []) ∧
      -- Their honest members are those of all the committees of the slot.
      selected.flatMap (fun pair => honestSigners honest pair.2) =
        committees.flatMap (honestSigners honest) ∧
      -- Its committee bits name the covered committees, in order of their positions.
      getCommitteeIndices (attestation.committeeBits electra) = selected.map (·.1.toUInt64) ∧
      -- Its bits are one per member of the covered committees in turn, set when honest.
      attestation.aggregationBits.bits.toList = selected.flatMap (fun pair =>
        List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) ∧
      -- Its signers are the honest members of the committees of the slot.
      (∃ indices, getAttestingIndices config state attestation = .ok indices ∧
        ∀ index, index ∈ indices ↔ index ∈ committees.flatMap (honestSigners honest)) ∧
      -- Take the attester domain at the target epoch and the signing root of the data.
      (∀ (before : fork < .pq) domain root,
        getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
        computeSigningRoot data domain = .ok root →
        -- Each covered committee has a joint of the signatures of its honest members.
        ∃ joints, List.Forall₂ (fun keys joint => ∃ signatures,
            List.Forall₂ (fun secret signature =>
              Signatures.sign secret (Base.bytesOfVector root) = .ok signature) keys signatures ∧
            Signatures.aggregate signatures.toArray = .ok joint)
          (selected.map fun pair => (honestSigners honest pair.2).map key) joints ∧
          -- The signature aggregates those joints.
          Signatures.aggregate joints.toArray = .ok (attestation.signature before)) ∧
      selected ≠ [] ∧
      honestCommittees config state honest data.slot = .ok (selected.map (·.1.toUInt64)) := by
  -- The committees of the slot with an honest member, each with its position.
  obtain ⟨selected, covered, good, increasing, ordered, flat, -⟩ :=
    selected_exists (honest := honest) committeesOk
  -- The aggregate joins the honest attestations of those committees.
  unfold honestSlotAggregate at built
  obtain ⟨keys, keysOk, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff, covered, Except.ok.injEq] at keysOk
  subst keysOk
  obtain ⟨aggregates, aggregatesOk, built⟩ := bind_ok_iff.mp built
  -- The aggregate is the joined one, which is not at the point at infinity.
  obtain ⟨onChain, onChainOk, built⟩ := bind_ok_iff.mp built
  cases onChain with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at built
  | some onChain =>
  simp only [pure, Except.pure, Except.ok.injEq] at built
  rw [built] at onChainOk
  have made := List.forall₂_map_left_iff.mp
    (List.mapM_eq_ok_iff_forall₂.mp (mapError_ok_iff.mp aggregatesOk))
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  obtain ⟨named, datas, bitsEq, joined⟩ := honestAttestations_spec electra domained rooted
    (fun pair member => (good pair member).2.1) made
  obtain ⟨bitsOf, signatureOf, ⟨first, firstMember, dataOf⟩, committeeBitsOf⟩ :=
    computeOnChainAggregate_of_ordered named ordered onChainOk
  have sameData : attestation.data = data := dataOf.trans (datas first firstMember)
  -- The bits are those of the committees in turn, one per member, set when it is honest.
  have split : attestation.aggregationBits.bits.toList = [] ++ selected.flatMap fun pair =>
      List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest) := by
    rw [bitsOf, bitsEq, foldl_append_toList]
    simp
  -- The committee bits name the committees, each below the largest number of committees.
  have inside : ∀ position ∈ selected.map (·.1),
      position < (maxCommitteesPerSlot preset fork).toNat := by
    intro position member
    obtain ⟨pair, kept, rfl⟩ := List.mem_map.mp member
    obtain ⟨aggregate, -, one⟩ := exists_mem_of_forall₂ named
      (List.mem_map_of_mem (f := fun pair : Nat × Array ValidatorIndex => pair.1.toUInt64) kept)
    have below := lt_of_mem_getCommitteeIndices (one ▸ List.mem_singleton_self _)
    rwa [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt'
      (Nat.lt_trans (good pair kept).1 (UInt64.toNat_lt _))] at below
  have indices : getCommitteeIndices (attestation.committeeBits electra) =
      selected.map (·.1.toUInt64) := by
    rw [committeeBitsOf]
    have same : selected.map (·.1.toUInt64) = (selected.map (·.1)).map Nat.toUInt64 := by
      rw [List.map_map]
      rfl
    rw [same]
    exact getCommitteeIndices_ofFn_contains increasing inside
  -- Some aggregate is joined, so some committee is covered.
  have nonempty : selected ≠ [] := fun empty => by
    subst empty
    rw [List.forall₂_nil_left_iff.mp made] at firstMember
    cases firstMember
  refine ⟨sameData, selected, good, flat, indices, by rw [split, List.nil_append], ?_,
    fun before other otherRoot otherDomained otherRooted => ?_, nonempty, covered⟩
  · -- The signers are the honest members of the committees.
    rcases selected with _ | ⟨pair, rest⟩
    · -- Some aggregate is joined, so some committee is covered.
      rw [List.forall₂_nil_left_iff.mp made] at firstMember
      cases firstMember
    -- The first committee has an honest member, so it is nonempty and read the shuffle.
    obtain ⟨signer, signerMem⟩ :=
      List.exists_mem_of_ne_nil _ (good pair List.mem_cons_self).2.2
    obtain ⟨active, shuffled, shuffleOk⟩ :=
      attesterShuffle_ok_of_getBeaconCommittee (good pair List.mem_cons_self).2.1
        (Array.size_pos_of_mem (mem_honestSigners.mp signerMem).1)
    obtain ⟨attesters, attestersOk, members⟩ := committeesAttestersOf_honest shuffleOk
      (pair :: rest) (fun pair member => (good pair member).2.1) split
    refine ⟨sortedSet attesters, ?_, fun index => ?_⟩
    · rw [getAttestingIndices_of_attesterShuffle (sameData ▸ shuffleOk)]
      unfold attestingIndicesOf
      rw [dite_eq_left electra, indices, sameData]
      simp only [List.length_nil] at attestersOk
      simp only [attestersOk, bind, Except.bind, pure, Except.pure]
    · rw [mem_sortedSet, members, ← flat, List.mem_flatMap]
  · -- The signature joins the aggregates of the committees, each of their honest members.
    rw [domained, Except.ok.injEq] at otherDomained
    subst otherDomained
    rw [rooted, Except.ok.injEq] at otherRooted
    subst otherRooted
    exact ⟨_, joined before, signatureOf before⟩

/-! ## The statements of the honest aggregate of a slot -/

/-- The attesters of a committee whose bits, from an offset, are set when a member is honest.

They are the honest members, in committee order. -/
private theorem committeeAttesters_eq_honest {honest : Finset ValidatorIndex}
    {committee : Array ValidatorIndex} {bits : Array Bool} {before after : List Bool}
    (split : bits.toList = before ++ ((List.ofFn fun seat : Fin committee.size =>
      decide (committee[seat] ∈ honest)) ++ after)) :
    committeeAttesters bits before.length committee =
      .ok (committee.toList.filter (· ∈ honest)) := by
  have sized : before.length + committee.size ≤ bits.size := by
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.length_append, List.length_ofFn] at lengths
    omega
  have read : ∀ seat (inside : seat < committee.size),
      bits.getD (before.length + seat) false = decide (committee[seat] ∈ honest) := by
    intro seat inside
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, split,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using inside)]
    simp [inside]
  unfold committeeAttesters
  rw [ite_eq_right (by omega)]
  congr 1
  rw [List.filterMap_congr (g := (fun member =>
      if decide (member ∈ honest) then some member else none) ∘ Prod.fst) fun pair listed => by
    obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp listed)
    simp only [Array.length_toList] at inside
    simp only [Function.comp_apply, read _ inside]
    simp [← found]]
  rw [← List.filterMap_map, List.zipIdx_map_fst, ← List.filterMap_eq_filter]
  rfl

/-- From PQ, bits for the honest members of committees give one group of attesters per committee.

Each group is the honest members of its committee, in committee order. -/
private theorem committeesAttesterGroupsOf_honest {honest : Finset ValidatorIndex} {slot : Slot}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    {bits : Array Bool} (selected : List (Nat × Array ValidatorIndex))
    (good : ∀ pair ∈ selected, getBeaconCommittee config state slot pair.1.toUInt64 = .ok pair.2)
    {before : List Bool}
    (split : bits.toList = before ++ selected.flatMap fun pair =>
      List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) :
    committeesAttesterGroupsOf preset slot bits
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)) active shuffled
        (selected.map (·.1.toUInt64)) before.length =
      .ok (selected.map fun pair => pair.2.toList.filter (· ∈ honest)) := by
  induction selected generalizing before with
  | nil => rfl
  | cons pair rest ih =>
    rw [List.flatMap_cons, ← List.append_assoc] at split
    have here := committeeAttesters_eq_honest (List.append_assoc _ _ _ ▸ split)
    have there := ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    rw [List.length_append, List.length_ofFn] at there
    have committeeOf := good pair List.mem_cons_self
    rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk] at committeeOf
    simp only [List.map_cons, committeesAttesterGroupsOf, committeeOf, here, there, bind,
      Except.bind, pure, Except.pure]

/-- A map over a list as an array with a value relates each element to the value at its place. -/
private theorem forall₂_of_mapM_toArray {α β ε : Type} {f : α → Except ε β} {xs : List α}
    {ys : Array β} (mapped : xs.toArray.mapM f = .ok ys) :
    List.Forall₂ (fun x y => f x = .ok y) xs ys.toList := by
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray] at mapped
  cases listed : xs.mapM f with
  | error => simp [listed, Functor.map, Except.map] at mapped
  | ok zs =>
    simp only [listed, Functor.map, Except.map, Except.ok.injEq] at mapped
    subst mapped
    simpa using List.mapM_eq_ok_iff_forall₂.mp listed

/-- A map over a list as an array does not fail when each element has a value. -/
private theorem mapM_toArray_ne_error {α β ε : Type} {f : α → Except ε β} {xs : List α}
    (each : ∀ x ∈ xs, ∃ y, f x = .ok y) {error : ε}
    (failed : xs.toArray.mapM f = .error error) : False := by
  obtain ⟨ys, mapped⟩ := mapM_exists_ok each
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapped] at failed
  cases failed

/-- A map over the images of a list has a value when each image has one, related to its source. -/
private theorem exists_mapM_map_toArray {α β γ ε : Type} {f : β → Except ε γ} {g : α → β}
    {related : α → γ → Prop} {xs : List α} (each : ∀ x ∈ xs, ∃ y, f (g x) = .ok y ∧ related x y) :
    ∃ ys : List γ, (xs.map g).toArray.mapM f = .ok ys.toArray ∧ List.Forall₂ related xs ys := by
  obtain ⟨ys, mapped⟩ := mapM_exists_ok (f := f) (xs := xs.map g) fun y member => by
    obtain ⟨x, listed, rfl⟩ := List.mem_map.mp member
    exact (each x listed).imp fun _ found => found.1
  refine ⟨ys, by rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapped]; rfl, ?_⟩
  have pairs := List.forall₂_map_left_iff.mp (List.mapM_eq_ok_iff_forall₂.mp mapped)
  refine forall₂_imp_of_mem pairs fun x y listed found => ?_
  obtain ⟨other, otherFound, holds⟩ := each x listed
  rw [found, Except.ok.injEq] at otherFound
  exact otherFound ▸ holds

/-- From PQ, the statements of the honest aggregate of a slot, one for each committee it covers.

The covered committees are the honest committees of the slot, each at its position.

Each position is below the count of committees of the slot.

Each statement holds the leanXMSS keys of the honest members of its committee, in committee order.

Its message is the signing root of the data, under the attester domain at the target epoch.

The registry must hold each honest member of a committee of the slot. -/
theorem getAttestationStatements_honestSlotAggregate (electra : .pectra ≤ fork)
    (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    {attestation : Attestation preset fork}
    (registered : ∀ committeeIndex committee,
      committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator, getValidator state index = .ok validator)
    (built : honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data
      = .ok attestation) :
    ∃ (selected : List (Nat × Array ValidatorIndex)) (domain : Domain) (root : Root)
      (statements : List XMSSAggregateStatement),
      honestCommittees config state honest data.slot = .ok (selected.map (·.1.toUInt64)) ∧
      (∀ pair ∈ selected,
        pair.1 <
          (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat ∧
        getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2) ∧
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
      getAttestationStatements config state pq attestation = .ok statements.toArray ∧
      List.Forall₂ (fun pair statement => statement.message = padToMessage root ∧
          List.Forall₂ (fun index pubkey => ∃ validator,
              getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey)
            (pair.2.toList.filter (· ∈ honest)) statement.pubkeys.toList)
        selected statements := by
  obtain ⟨committees, committeesOk⟩ := committees_of_honestSlotAggregate electra built
  obtain ⟨sameData, selected, good, -, indices, split, -, -, nonempty, covered⟩ :=
    honestSlotAggregate_spec electra committeesOk built
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  -- The first committee has an honest member, so it is nonempty and read the shuffle.
  obtain ⟨signer, signerMem⟩ :=
    List.exists_mem_of_ne_nil _ (good first List.mem_cons_self).2.2
  obtain ⟨active, shuffled, shuffleOk⟩ :=
    attesterShuffle_ok_of_getBeaconCommittee (good first List.mem_cons_self).2.1
      (Array.size_pos_of_mem (mem_honestSigners.mp signerMem).1)
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  have groups := committeesAttesterGroupsOf_honest shuffleOk (first :: rest)
    (fun pair member => (good pair member).2.1) (before := []) (by rw [split, List.nil_append])
  rw [getAttestationStatements_of_attesterShuffle pq (by rw [sameData]; exact shuffleOk)]
  unfold attestationStatementsOf
  rw [indices, sameData]
  simp only [List.length_nil] at groups
  simp only [liftAccessor, liftSsz, domained, rooted, groups, Except.mapError, bind, Except.bind]
  refine (exists_mapM_map_toArray ?_).elim fun statements ⟨statementsOk, related⟩ =>
    ⟨first :: rest, domain, root, statements, covered,
      fun pair member => ⟨(good pair member).1, (good pair member).2.1⟩, rfl, rooted, statementsOk,
      related⟩
  -- Each honest member of a committee is in the registry, so its leanXMSS key is read.
  intro pair member
  have each : ∀ index ∈ pair.2.toList.filter (· ∈ honest), ∃ validator,
      getValidator state index = .ok validator :=
    fun index listed => registered pair.1.toUInt64 pair.2
      (Uint64.toUInt64_lt_of_lt (good pair member).1) (good pair member).2.1 index
      (Array.mem_toList_iff.mp (List.mem_filter.mp listed).1)
      (by simpa using (List.mem_filter.mp listed).2)
  split
  · rename_i failed
    exact (mapM_toArray_ne_error (fun index listed => by
      obtain ⟨validator, found⟩ := each index listed
      exact ⟨_, by simp only [found]; rfl⟩) failed).elim
  · rename_i pubkeys mapped
    refine ⟨{ pubkeys, message := padToMessage root }, rfl, rfl, ?_⟩
    refine forall₂_imp_of_mem (forall₂_of_mapM_toArray mapped) fun index pubkey listed read => ?_
    obtain ⟨validator, found⟩ := each index listed
    simp only [found] at read
    exact ⟨validator, found, Except.ok.inj read⟩

/-! ## The STARK proofs of the honest aggregate of a slot -/

/-- From PQ: the STARK proofs of the honest attestations of the committees of a slot, in order.

There is one for each committee of the slot that has an honest member, by its aggregator. -/
def honestSlotProofs (pq : .pq ≤ fork) (config : Config) (state : BeaconState preset fork)
    (honest : Finset ValidatorIndex) (key : ValidatorIndex → Signatures.SecretKey)
    (prover : XMSSProver) (xmssKey : ValidatorIndex → Since .pq fork Bytes32)
    (xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64)
    (aggregator : XMSSProver)
    (data : AttestationData) : Except ProposerError (List (AttestationProof preset)) := do
  -- The committees of the slot that have an honest member.
  let committees ← (honestCommittees config state honest data.slot).mapError .accessor
  -- The proof of the honest attestation of each of them.
  (committees.mapM (honestAttestationProof pq config state honest key prover xmssKey xmssLeaf
    aggregator data)).mapError .duty

/-- Two lists of keys that the validators at the same indices hold are the same. -/
private theorem eq_of_forall₂_xmssPubkey {indices : List ValidatorIndex} :
    ∀ {first second : List XMSSPubkey},
      List.Forall₂ (fun index pubkey => ∃ validator,
        getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey) indices first →
      List.Forall₂ (fun index pubkey => ∃ validator,
        getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey) indices second →
      first = second := by
  induction indices with
  | nil =>
    intro first second one two
    rw [List.forall₂_nil_left_iff.mp one, List.forall₂_nil_left_iff.mp two]
  | cons index rest ih =>
    intro first second one two
    cases one with
    | cons headOne tailOne =>
    cases two with
    | cons headTwo tailTwo =>
    obtain ⟨validator, found, rfl⟩ := headOne
    obtain ⟨other, otherFound, rfl⟩ := headTwo
    rw [found, Except.ok.injEq] at otherFound
    rw [otherFound, ih tailOne tailTwo]

/-- From PQ, the proofs of the honest committees of a slot each prove the statement of theirs.

The statements are those of the honest members of each committee, in committee order. -/
private theorem exists_parts_of_honestAttestationProof (pq : .pq ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover aggregator : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {checks : XMSSChecks}
    {data : AttestationData} {domain : Domain} {root : Root}
    (keyPairs : ∀ committeeIndex committee,
      committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root, checks.verify validator.xmssPubkey root
          (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    (proves : aggregator.ProveCompleteOn checks)
    (domained : getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    (rooted : computeSigningRoot data domain = .ok root) :
    ∀ {selected : List (Nat × Array ValidatorIndex)} {statements : List XMSSAggregateStatement}
      {proofs : List (AttestationProof preset)},
      (∀ pair ∈ selected,
        pair.1 <
          (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat ∧
        getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2) →
      List.Forall₂ (fun pair statement => statement.message = padToMessage root ∧
          List.Forall₂ (fun index pubkey => ∃ validator,
              getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey)
            (pair.2.toList.filter (· ∈ honest)) statement.pubkeys.toList) selected statements →
      List.Forall₂ (fun pair proof => honestAttestationProof pq config state honest key prover
          xmssKey xmssLeaf aggregator data pair.1.toUInt64 = .ok proof) selected proofs →
      ∃ parts : List (Array XMSSAggregateStatement × AttestationProof preset),
        parts.flatMap (·.1.toList) = statements ∧
        (∀ part ∈ parts, checks.verifyAggregates part.1 ⟨part.2.data⟩ = true) ∧
        parts.map (·.2) = proofs
  | [], _, _, _, stated, proven => by
    rw [List.forall₂_nil_left_iff.mp stated, List.forall₂_nil_left_iff.mp proven]
    exact ⟨[], rfl, nofun, rfl⟩
  | pair :: rest, _, _, good, .cons ⟨message, keys⟩ stated, .cons made proven => by
    rename_i statement statements proof proofs
    obtain ⟨parts, flat, verified, proved⟩ := exists_parts_of_honestAttestationProof pq keyPairs
      proves domained rooted (fun other member => good other (List.mem_cons_of_mem _ member))
      stated proven
    -- The proof of the committee proves a statement, which is the statement of the committee.
    obtain ⟨committee, domain', root', statement', committeeOk, domained', rooted', message',
      keys', verifies, -⟩ := honestAttestationProof_spec pq
        (fun committee => keyPairs _ committee
          (Uint64.toUInt64_lt_of_lt (good pair List.mem_cons_self).1)) proves made
    rw [(good pair List.mem_cons_self).2, Except.ok.injEq] at committeeOk
    subst committeeOk
    rw [domained, Except.ok.injEq] at domained'
    subst domained'
    rw [rooted, Except.ok.injEq] at rooted'
    subst rooted'
    have same : statement' = statement := by
      obtain ⟨pubkeys', messageOf'⟩ := statement'
      obtain ⟨pubkeys, messageOf⟩ := statement
      have keysEq := eq_of_forall₂_xmssPubkey keys' keys
      simp only at message message' keysEq
      rw [Array.toList_inj.mp keysEq, message, message']
    subst same
    refine ⟨(#[statement'], proof) :: parts, by simp [flat], fun part member => ?_,
      by rw [List.map_cons, proved]⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact verifies
    · exact verified part member

/-- From PQ, the proofs of the honest aggregate of a slot prove its statements.

There is one part for each committee that the aggregate covers, with its statement and its proof.

The statements of the aggregate are those of the parts, one after another.

Each honest member of a committee of the slot must own its leanXMSS key.

The aggregators must prove their signatures. -/
theorem honestSlotProofs_spec (pq : .pq ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover aggregator : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {checks : XMSSChecks}
    {data : AttestationData} {attestation : Attestation preset fork}
    {proofs : List (AttestationProof preset)}
    (keyPairs : ∀ committeeIndex committee,
      committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root, checks.verify validator.xmssPubkey root
          (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    (proves : aggregator.ProveCompleteOn checks)
    (built : honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover
      xmssKey xmssLeaf data = .ok attestation)
    (proven : honestSlotProofs pq config state honest key prover xmssKey xmssLeaf aggregator data
      = .ok proofs) :
    ∃ parts : List (Array XMSSAggregateStatement × AttestationProof preset),
      getAttestationStatements config state pq attestation =
        .ok (parts.flatMap (·.1.toList)).toArray ∧
      (∀ part ∈ parts, checks.verifyAggregates part.1 ⟨part.2.data⟩ = true) ∧
      parts.map (·.2) = proofs := by
  obtain ⟨selected, domain, root, statements, covered, good, domained, rooted, stated, related⟩ :=
    getAttestationStatements_honestSlotAggregate (Nat.le_trans (by decide) pq) pq
      (fun committeeIndex committee below committeeOk index member honestIndex =>
        (keyPairs committeeIndex committee below committeeOk index member honestIndex).imp
          fun _ found => found.1) built
  unfold honestSlotProofs at proven
  rw [covered, mapError_ok_bind, mapError_ok_iff] at proven
  have made := List.forall₂_map_left_iff.mp (List.mapM_eq_ok_iff_forall₂.mp proven)
  obtain ⟨parts, flat, verified, proved⟩ := exists_parts_of_honestAttestationProof pq keyPairs
    proves domained rooted good related made
  exact ⟨parts, by rw [stated, flat], verified, proved⟩

/-- From Electra, the honest aggregate of a slot is accepted, and flags its honest members. -/
theorem processAttestation_honestSlotAggregate {budget scoreBound : Nat}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committees : List (Array ValidatorIndex)}
    {attestation : Attestation preset fork} (parentSlot : Slot)
    -- An epoch has two slots at least, and the buffer of block roots reaches the epoch before.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas, the buffer of block roots reaches two epochs back.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the length of the buffer of block roots fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The effective balance increment is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the budget.
    (holds : WithinBudget budget scoreBound state)
    -- From Altair, the lists of participation flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Gloas, each pending payment has room for the validators that may still weigh it.
    (paid : PaymentRoom state)
    -- The budget plus 64 base reward ceilings per validator fits in 64 bits.
    (room : budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch is the previous or the current epoch.
    (recent : data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch is the epoch of the slot of the data.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    -- The slot of the data is before the slot of the state.
    (past : data.slot.toNat < state.slot.toNat)
    -- The slot of the data plus the inclusion delay is at most the slot of the state.
    (early : fork < .pq →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (earlyPq : .pq ≤ fork →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- From Gloas the index is the payload vote, 0 at its own slot, and before Gloas it is 0.
    (indexed : if .glamsterdam ≤ fork then
        data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0)
      else data.index = 0)
    -- The committees of the slot, read at each position below the count, are `committees`.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees)
    -- The number of active validators times the number of committees of the epoch fits in 64 bits.
    (shuffleRoom : (getActiveValidatorIndices state (computeEpochAtSlot preset data.slot)).length *
      ((getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The source is the justified checkpoint of the epoch of the target.
    (source : data.source = if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The registry holds the public key of the secret key of each honest validator.
    (registered : ∀ index ∈ honest, ∃ validator,
      getValidator state index = .ok validator ∧
        (fork < .pq → validator.pubkey = Signatures.skToPk (key index)))
    -- The secret keys of the honest members of the committees of the slot do not sum to zero.
    (sum : fork < .pq →
      (((committees.flatMap (honestSigners honest)).map key).map (·.val)).sum ≠ 0)
    -- The proposer is a validator of the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- The honest aggregate of the slot is `attestation`.
    (built : honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data
      = .ok attestation) :
    -- The attestation step, with the BLS check, accepts it with a state `after`.
    ∃ after, processAttestation config .bls state parentSlot attestation = .ok after ∧
      -- When the state holds the target root, each honest member holds the timely target flag.
      (getBlockRoot state data.target.epoch = .ok data.target.root →
        ∀ committee ∈ committees, ∀ index ∈ committee, index ∈ honest →
          TargetFlagAt (recentParticipation after (Nat.le_trans (by decide) electra)
            (data.target.epoch == getCurrentEpoch state)) index.toNat) := by
  -- From Gloas a vote for the block of its own slot has index 0.
  have payloadIndex : .glamsterdam ≤ fork →
      isAttestationSameSlot state data = .ok true → data.index = 0 := fun gloas same => by
    rw [ite_eq_left gloas] at indexed
    exact indexed.2 same
  obtain ⟨sameData, selected, good, flat, indices, split, ⟨found, computed, membersAll⟩,
    signed, -⟩ := honestSlotAggregate_spec electra committeesOk built
  -- Each committee has an honest attester, and the bits run over the committees exactly.
  have committeesChecked : checkAttestationCommittees config state attestation = .ok () := by
    have size := attestationCommitteesSize_honest holds.within (sameData ▸ slotEpoch) selected
      (sameData ▸ good) (bits := attestation.aggregationBits.bits) (before := [])
      (split.trans (List.nil_append _).symm)
    rw [sameData, List.length_nil] at size
    -- From Gloas the index is the payload vote, below 2, and before it the index is 0.
    refine (checkAttestationCommittees_eq_ok_iff_of_electra electra).mpr ⟨?_, ?_⟩
    · rw [sameData]
      by_cases gloas : .glamsterdam ≤ fork
      · rw [ite_eq_left gloas] at indexed ⊢
        exact indexed.1
      · rw [ite_eq_right gloas] at indexed ⊢
        exact indexed
    · rw [indices, sameData]
      exact size
  -- The committees of the slot do not overlap, so the signers are distinct.
  have distinct : (committees.flatMap (honestSigners honest)).Nodup :=
    (getBeaconCommittees_nodup holds.within shuffleRoom committeesOk).sublist
      (flatMap_honestSigners_sublist honest committees)
  have permuted : found.Perm (committees.flatMap (honestSigners honest)) :=
    (List.perm_ext_iff_of_nodup ((getAttestingIndices_sorted computed).imp
      fun {first second} lt (same : first = second) => UInt64.lt_irrefl _ (same ▸ lt))
      distinct).mpr membersAll
  -- The aggregate signature verifies under the keys of all signers.
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  have flatKeys : (selected.map fun pair => (honestSigners honest pair.2).map key).flatten =
      (committees.flatMap (honestSigners honest)).map key := by
    rw [← flat, List.map_flatMap, List.flatMap]
  -- Before PQ the aggregate carries a BLS signature, which verifies.
  have valid : ∀ before : fork < .pq, ∃ indexed,
      getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
        isValidIndexedAttestation config .bls state indexed = .ok true := by
    intro before
    -- The signers are the honest members of the committees, and there is one at least.
    have signersNonempty : committees.flatMap (honestSigners honest) ≠ [] := by
      intro empty
      exact sum before (by rw [empty]; rfl)
    have sum := sum before
    obtain ⟨joints, joined, signatureOf⟩ := signed before domain root domained rooted
    have verifies := Signatures.fastAggregateVerify_aggregate_of_groups joined
      (by rw [flatKeys]; simpa using signersNonempty) (by rwa [flatKeys]) signatureOf
    rw [flatKeys] at verifies
    exact isValidIndexedAttestation_of_fastAggregateVerify before computed sameData permuted
      signersNonempty
      (fun index member => (registered index
        (mem_honestSigners.mp (List.mem_flatMap.mp member).choose_spec.2).2).imp
          fun _ found => ⟨found.1, found.2 before⟩)
      domained rooted (by simpa only [List.map_map] using verifies)
  -- From Electra the deadline of the inclusion window is gone.
  have deadline : fork < .dencun →
      state.slot.toNat ≤ data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat := fun dencun =>
    absurd (Nat.le_trans (by decide : Base.Fork.dencun ≤ .pectra) electra)
      (Nat.not_le_of_lt dencun)
  subst sameData
  obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok
    (Nat.le_trans (by decide) electra) parentSlot roots gloasRoots slotRoom increment
    scaled holds participation room recent slotEpoch past early earlyPq deadline committeesChecked
    source payloadIndex paid valid (fun _ => ⟨found, computed⟩) proposer
  refine ⟨after, processed, fun rooted committee member index seated honestMember =>
    flags _ computed rooted index ((membersAll index).mpr ?_)⟩
  exact List.mem_flatMap.mpr ⟨committee, member, mem_honestSigners.mpr ⟨seated, honestMember⟩⟩

/-- From Electra, the honest aggregate of a slot holds its data, and only honest signers. -/
theorem honestSlotAggregate_signers
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    {attestation : Attestation preset fork}
    -- The honest aggregate of the slot is `attestation`.
    (built : honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data
      = .ok attestation) :
    -- Each of its signers is honest.
    attestation.data = data ∧ ∀ indices, getAttestingIndices config state attestation =
      .ok indices →
      -- It is a member of a committee of the slot, below the count.
      ∀ index ∈ indices, index ∈ honest ∧ ∃ committeeIndex committee,
        committeeIndex < getCommitteeCountPerSlot config state
          (computeEpochAtSlot preset data.slot) ∧
        getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
        index ∈ committee := by
  -- The committees of the slot have values, since the aggregate reads them.
  obtain ⟨committees, committeesOk⟩ := committees_of_honestSlotAggregate electra built
  obtain ⟨sameData, selected, good, flat, -, -, ⟨found, computed, membersAll⟩, -⟩ :=
    honestSlotAggregate_spec electra committeesOk built
  refine ⟨sameData, fun indices indicesOk index member => ?_⟩
  rw [computed, Except.ok.injEq] at indicesOk
  subst indicesOk
  have signer := (membersAll index).mp member
  rw [← flat, List.mem_flatMap] at signer
  obtain ⟨pair, kept, signer⟩ := signer
  obtain ⟨below, committeeOk, -⟩ := good pair kept
  obtain ⟨seated, honestMember⟩ := mem_honestSigners.mp signer
  exact ⟨honestMember, pair.1.toUInt64, pair.2, Uint64.toUInt64_lt_of_lt below, committeeOk, seated⟩

/-- From Electra, each honest member of a committee of the slot attests the honest aggregate.

The committee is read below the count of the slot. -/
theorem honestSlotAggregate_attests (electra : .pectra ≤ fork)
    {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    {attestation : Attestation preset fork}
    (built : honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data
      = .ok attestation)
    {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    (below : committeeIndex <
      getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot))
    (committeeOk : getBeaconCommittee config state data.slot committeeIndex = .ok committee)
    {index : ValidatorIndex} (seated : index ∈ committee) (honestMember : index ∈ honest) :
    ∃ indices, getAttestingIndices config state attestation = .ok indices ∧ index ∈ indices := by
  obtain ⟨committees, committeesOk⟩ := committees_of_honestSlotAggregate electra built
  obtain ⟨-, -, -, -, -, -, ⟨indices, computed, membersAll⟩, -⟩ :=
    honestSlotAggregate_spec electra committeesOk built
  refine ⟨indices, computed, (membersAll index).mpr (List.mem_flatMap.mpr ⟨committee, ?_,
    mem_honestSigners.mpr ⟨seated, honestMember⟩⟩)⟩
  exact mem_of_mapM_getBeaconCommittee committeesOk (UInt64.lt_iff_toNat_lt.mp below) committeeOk

end EthLib.Consensus
