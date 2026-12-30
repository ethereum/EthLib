module

public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import Mathlib.Data.List.Dedup
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.OnChainAggregate

/-!
# Votes that a proposer's join of aggregates keeps

[Gasper, Definition 4.2][gasper] idealizes a proposer that includes all new attestations.

From Electra, [EIP-7549] lets committees with equal data share one entry.

For compatible aggregates, the number of distinct data values gives the exact space needed.

Which list a proposer chooses is not modelled.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
[gasper]: https://arxiv.org/pdf/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork}

open scoped Classical in
/-- The candidates whose messages reached a validator before it chose the inputs. -/
noncomputable def receivedAttestations (view : Set (Message preset fork))
    (candidates : List (Attestation preset fork)) : List (Attestation preset fork) :=
  candidates.filter fun a => decide (.attestation a ∈ view)

/-- A candidate is received exactly when its message is in the view. -/
theorem mem_receivedAttestations {view : Set (Message preset fork)}
    {xs : List (Attestation preset fork)} {a : Attestation preset fork} :
    a ∈ receivedAttestations view xs ↔ a ∈ xs ∧ .attestation a ∈ view := by
  simp [receivedAttestations]

/-- A list whose messages all reached the validator is received whole. -/
theorem receivedAttestations_eq_self {view : Set (Message preset fork)}
    {xs : List (Attestation preset fork)} (delivered : ∀ a ∈ xs, .attestation a ∈ view) :
    receivedAttestations view xs = xs := by
  classical
  exact List.filter_eq_self.mpr fun a member => decide_eq_true (delivered a member)

/-- Before Electra take the first received aggregate, and from Electra try to join the group. -/
noncomputable def proposalAttestation (view : Set (Message preset fork))
    (group : List (Attestation preset fork)) : Option (Attestation preset fork) :=
  let received := receivedAttestations view group
  if electra : .pectra ≤ fork then
    -- An unsuccessful join supplies no candidate for the body.
    match computeOnChainAggregate electra received with
    | .ok result => result
    | .error _ => none
  else received.head?

/-- From Electra a group gives an entry exactly when its join returns an attestation. -/
theorem proposalAttestation_eq_some_iff (electra : .pectra ≤ fork)
    {view : Set (Message preset fork)} {group : List (Attestation preset fork)}
    {entry : Attestation preset fork} :
    proposalAttestation view group = some entry ↔
      computeOnChainAggregate electra (receivedAttestations view group) = .ok (some entry) := by
  unfold proposalAttestation
  dsimp only
  rw [dite_eq_left electra]
  cases computeOnChainAggregate electra (receivedAttestations view group) <;> simp

/-- Conditions for one received group to preserve its committee votes. -/
def JoinsVotes (state : BeaconState preset fork) (view : Set (Message preset fork))
    (group : List (Attestation preset fork)) (data : AttestationData) : Prop :=
  let received := receivedAttestations view group
  if electra : .pectra ≤ fork then
    -- An equal target alone does not give equal attestation data.
    (∀ a ∈ received, a.data = data) ∧
    -- Each aggregate names one committee and has a bit per seat.
    (∀ a ∈ received, ∃ index committee,
      getCommitteeIndices (a.committeeBits electra) = [index] ∧
      getBeaconCommittee state data.slot index = .ok committee ∧
      a.aggregationBits.bits.size = committee.size) ∧
    -- The committees differ.
    (received.flatMap fun a => getCommitteeIndices (a.committeeBits electra)).Nodup
  else group.length = 1

/-- The proposer's result for a group holding a delivered aggregate keeps its attesters. -/
theorem JoinsVotes.includes {state : BeaconState preset fork}
    {view : Set (Message preset fork)} {group : List (Attestation preset fork)}
    -- The network aggregate belongs to this group.
    {network : Attestation preset fork} (selected : network ∈ group)
    -- Its message reaches the proposer.
    (received : .attestation network ∈ view)
    -- The group has the right shape.
    (joins : JoinsVotes state view group network.data)
    -- The proposer's result for the group is `a`.
    {a : Attestation preset fork} (result : proposalAttestation view group = some a)
    {v : ValidatorIndex} {signers : List ValidatorIndex}
    -- The network aggregate has these attesters.
    (computed : getAttestingIndices state network = .ok signers)
    -- The voter is among them.
    (member : v ∈ signers) :
    -- The result carries the same data.
    a.data = network.data ∧
      -- Its attesters include the voter.
      ∃ indices, getAttestingIndices state a = .ok indices ∧ v ∈ indices := by
  unfold JoinsVotes at joins
  dsimp only at joins
  split at joins
  · rename_i electra
    obtain ⟨same, single, distinct⟩ := joins
    have joined := (proposalAttestation_eq_some_iff electra).mp result
    obtain ⟨indices, read, members⟩ :=
      mem_getAttestingIndices_computeOnChainAggregate same single distinct joined
    exact ⟨computeOnChainAggregate_data same joined, indices, read,
      (members v).mpr ⟨network, mem_receivedAttestations.mpr ⟨selected, received⟩, signers,
        computed, member⟩⟩
  · rename_i early
    obtain ⟨one, rfl⟩ := List.length_eq_one_iff.mp joins
    obtain rfl := List.mem_singleton.mp selected
    unfold proposalAttestation at result
    dsimp only at result
    rw [dite_eq_right_of_eq_false (eq_false early)] at result
    -- The only candidate of the group is the network aggregate.
    obtain ⟨one, -⟩ := mem_receivedAttestations.mp (List.mem_of_head? result)
    obtain rfl := List.mem_singleton.mp one
    exact ⟨rfl, signers, computed, member⟩

/-! ## One body for a pool of delivered aggregates -/

open Cryptography.Bls

/-- The aggregates of the pool that share the full vote, including the slot and head. -/
def voteGroup (pool : List (Attestation preset fork)) (data : AttestationData) :
    List (Attestation preset fork) :=
  pool.filter fun a => decide (a.data = data)

/-- Conditions under which each group of equal votes can form one on-chain attestation.

A pool holds at most one aggregate per committee and data value. -/
structure JoinablePool (electra : .pectra ≤ fork) (state : BeaconState preset fork)
    (pool : List (Attestation preset fork)) : Prop where
  /-- Each aggregate names one committee and has one bit per seat at this state. -/
  single : ∀ a ∈ pool, ∃ index committee,
    getCommitteeIndices (a.committeeBits electra) = [index] ∧
    getBeaconCommittee state a.data.slot index = .ok committee ∧
    a.aggregationBits.bits.size = committee.size
  /-- Within each group the committees differ. -/
  distinct : ∀ data ∈ pool.map (·.data),
    ((voteGroup pool data).flatMap fun a => getCommitteeIndices (a.committeeBits electra)).Nodup
  /-- The bits of each group fit one attestation. -/
  fits : ∀ data ∈ pool.map (·.data),
    ((voteGroup pool data).map fun a => a.aggregationBits.bits.size).sum ≤ maxAttesters preset fork
  /-- In the proposer's committee order the signatures aggregate to a point other than infinity. -/
  signed : ∀ data ∈ pool.map (·.data), ∀ keyed,
    (voteGroup pool data).mapM (committeeOfAggregate electra) = .ok keyed →
    let ordered := keyed.mergeSort fun a b => a.1 ≤ b.1
    ∃ signature, Signatures.aggregate (ordered.map (·.2.signature)).toArray = .ok signature ∧
      signature ≠ Signatures.G2_POINT_AT_INFINITY

variable {electra : .pectra ≤ fork} {state : BeaconState preset fork}
  {view : Set (Message preset fork)} {pool : List (Attestation preset fork)}

/-- Each input of a joinable pool belongs to a group that joins successfully. -/
private theorem JoinablePool.join (ready : JoinablePool electra state pool)
    {network : Attestation preset fork} (member : network ∈ pool) :
    ∃ entry, computeOnChainAggregate electra (voteGroup pool network.data) = .ok (some entry) := by
  let group := voteGroup pool network.data
  have listed : network.data ∈ pool.map (·.data) := List.mem_map_of_mem member
  -- A single committee bit gives the key the proposer uses to sort each aggregate.
  obtain ⟨keyed, keyedOk⟩ : ∃ keyed, group.mapM (committeeOfAggregate electra) = .ok keyed := by
    apply mapM_exists_ok
    intro a inside
    obtain ⟨index, _, named, -⟩ := ready.single a (List.mem_filter.mp inside).1
    exact ⟨(index, a), committeeOfAggregate_eq_ok_iff.mpr ⟨by simp [named], rfl⟩⟩
  let ordered := keyed.mergeSort fun a b => a.1 ≤ b.1
  -- Sorting keeps the group and hence its total bit count.
  have perm : (ordered.map (·.2)).Perm group := by
    have seconds := map_of_mapM_ok (p := (·.2)) (q := id)
      (fun _ _ step => (committeeOfAggregate_eq_ok_iff.mp step).2) keyedOk
    simp only [List.map_id] at seconds
    rw [← seconds]
    exact (List.mergeSort_perm keyed _).map _
  have nonempty : ordered ≠ [] := by
    have present := perm.mem_iff.mpr (show network ∈ group by simp [group, voteGroup, member])
    exact fun empty => by simp [empty] at present
  have bound : ((ordered.map (·.2.aggregationBits.bits)).foldl (· ++ ·) #[]).size ≤
      maxAttesters preset fork := by
    have sizes := (perm.map fun a => a.aggregationBits.bits.size).sum_eq
    rw [← Array.length_toList, foldl_append_toList]
    simpa [List.length_flatMap, List.map_map, Function.comp_def] using
      sizes.le.trans (ready.fits _ listed)
  obtain ⟨signature, summed, apart⟩ := ready.signed _ listed keyed keyedOk
  have signed : blsAggregateSignatures (ordered.map (·.2.signature)).toArray =
      .ok (some signature) := blsAggregateSignatures_eq_ok_some_iff.mpr ⟨summed, apart⟩
  unfold computeOnChainAggregate
  rw [keyedOk, ok_bind]
  dsimp only
  rw [List.head?_eq_some_head nonempty]
  dsimp only
  rw [dite_eq_left bound, signed]
  exact ⟨_, rfl⟩

/-- One list holds the proposer's join for every input and keeps its data and voters. -/
def CoversPool (state : BeaconState preset fork) (view : Set (Message preset fork))
    (pool : List (Attestation preset fork)) (body : Attestations preset fork) : Prop :=
  ∀ network ∈ pool, ∃ entry ∈ body.data,
    entry.data = network.data ∧
    -- The input belongs to the received group whose join supplies this entry.
    let group := voteGroup pool network.data
    network ∈ receivedAttestations view group ∧ JoinsVotes state view group network.data ∧
    proposalAttestation view group = some entry ∧
    -- The entry has exactly the voters of the group's aggregates at this state.
    ∃ indices, getAttestingIndices state entry = .ok indices ∧
      ∀ v, v ∈ indices ↔ ∃ a ∈ group, ∃ signers, getAttestingIndices state a = .ok signers ∧
        v ∈ signers

/-- A list that covers a pool has one entry per distinct vote, whatever the pool. -/
theorem CoversPool.distinctData_le_size {body : Attestations preset fork}
    (covers : CoversPool state view pool body) :
    (pool.map (·.data)).dedup.length ≤ body.data.size := by
  have subset : (pool.map (·.data)).dedup ⊆ body.data.toList.map (·.data) := by
    intro data member
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp member)
    obtain ⟨entry, listed, same, -⟩ := covers a inside
    exact List.mem_map.mpr ⟨entry, Array.mem_toList_iff.mpr listed, same⟩
  simpa using (List.nodup_dedup _).length_le_of_subset subset

/-- In a minimum cover every entry joins a whole group of distinct committees. -/
theorem CoversPool.join_of_mem {body : Attestations preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The list covers the pool.
    (covers : CoversPool state view pool body)
    -- Its size is the number of distinct data values.
    (minimum : body.data.size = (pool.map (·.data)).dedup.length)
    -- Take any entry of this list.
    {entry : Attestation preset fork} (member : entry ∈ body.data) :
    -- Some aggregate of the pool has the entry's data.
    entry.data ∈ pool.map (·.data) ∧
      -- The committees of the group differ.
      ((voteGroup pool entry.data).flatMap fun a =>
        getCommitteeIndices (a.committeeBits electra)).Nodup ∧
      -- The proposer joined the entire group into this entry.
      computeOnChainAggregate electra (voteGroup pool entry.data) = .ok (some entry) := by
  classical
  -- If no data value needs this entry, fewer entries than data values would cover every value.
  let rest := body.data.toList.filter fun a => decide (a ≠ entry)
  have shorter : rest.length < body.data.toList.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨entry, Array.mem_toList_iff.mpr member, by simp⟩
  by_contra missing
  have subset : (pool.map (·.data)).dedup ⊆ rest.map (·.data) := by
    intro data listed
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
    obtain ⟨other, present, same, _, joins, result, -⟩ := covers a inside
    refine List.mem_map.mpr ⟨other, List.mem_filter.mpr
      ⟨Array.mem_toList_iff.mpr present, decide_eq_true ?_⟩, same⟩
    intro equal
    subst other
    -- Coverage entails delivery of every member of the group.
    have received : receivedAttestations view (voteGroup pool a.data) = voteGroup pool a.data :=
      receivedAttestations_eq_self fun b h => by
        obtain ⟨_, _, _, delivered, -⟩ := covers b (List.mem_filter.mp h).1
        exact (mem_receivedAttestations.mp delivered).2
    simp only [JoinsVotes, dite_eq_left electra, received] at joins
    rw [proposalAttestation_eq_some_iff electra, received] at result
    apply missing
    rw [same]
    exact ⟨List.mem_map_of_mem inside, joins.2.2, result⟩
  have bound := (List.nodup_dedup _).length_le_of_subset subset
  rw [List.length_map, ← minimum, ← Array.length_toList] at bound
  exact Nat.not_le_of_lt shorter bound

/-- From Electra the state of a cover reads the signers of each input aggregate. -/
theorem CoversPool.exists_getAttestingIndices
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {body : Attestations preset fork}
    -- The list covers the pool.
    (covers : CoversPool state view pool body)
    -- Take any aggregate of the pool.
    {a : Attestation preset fork} (member : a ∈ pool) :
    -- Its committee and its bits give a list of signers.
    ∃ indices, getAttestingIndices state a = .ok indices := by
  obtain ⟨_, _, _, received, joins, _⟩ := covers a member
  -- Each received input names one committee and has one bit per seat.
  simp only [JoinsVotes, dite_eq_left electra] at joins
  obtain ⟨-, single, -⟩ := joins
  obtain ⟨index, committee, named, found, sized⟩ := single a received
  obtain ⟨here, read⟩ := committeeAttesters_ok sized
  refine ⟨sortedSet here, ?_⟩
  simp only [getAttestingIndices_of_electra electra, named, committeesAttesters, found,
    bind, Except.bind, read, pure, Except.pure, List.append_nil]

/-- From Electra a joinable pool with room uses one entry per distinct vote. -/
theorem JoinablePool.exists_coversPool
    -- Every aggregate in the pool reached the proposer.
    (delivered : ∀ a ∈ pool, .attestation a ∈ view)
    -- For each vote the committees, bit lengths and signatures permit a join.
    (ready : JoinablePool electra state pool)
    -- The distinct full data values fit the block limit.
    (room : (pool.map (·.data)).dedup.length ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat) :
    -- One bounded list covers every aggregate.
    ∃ body : Attestations preset fork, CoversPool state view pool body ∧
      -- It uses the minimum number of entries.
      body.data.size = (pool.map (·.data)).dedup.length := by
  -- Try one join per data value, keeping only successful results.
  let votes := (pool.map (·.data)).dedup
  let entries := votes.filterMap fun data => proposalAttestation view (voteGroup pool data)
  have count : entries.toArray.size ≤ votes.length := by
    rw [List.size_toArray]
    exact List.length_filterMap_le _ _
  let body : Attestations preset fork := {
    data := entries.toArray
    bound := by
      apply Serialization.Ssz.withinBound_forkLimit_same
      simpa [parameters, electra] using count.trans room }
  have covers : CoversPool state view pool body := by
    intro network member
    let group := voteGroup pool network.data
    have selected : network ∈ group := by simp [group, voteGroup, member]
    have same : ∀ a ∈ group, a.data = network.data :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    -- Delivery leaves every member of the group in the join.
    have received : receivedAttestations view group = group :=
      receivedAttestations_eq_self fun a h => delivered a (List.mem_filter.mp h).1
    obtain ⟨entry, joined⟩ := ready.join member
    have result : proposalAttestation view group = some entry := by
      rw [proposalAttestation_eq_some_iff electra, received]
      exact joined
    have listed : entry ∈ body.data := by
      apply List.mem_toArray.mpr
      exact List.mem_filterMap.mpr
        ⟨network.data, List.mem_dedup.mpr (List.mem_map_of_mem member), result⟩
    -- The committee reads for the input also apply at the common slot.
    have single : ∀ a ∈ group, ∃ index committee,
        getCommitteeIndices (a.committeeBits electra) = [index] ∧
        getBeaconCommittee state network.data.slot index = .ok committee ∧
        a.aggregationBits.bits.size = committee.size := by
      intro a h
      rw [← same a h]
      exact ready.single a (List.mem_filter.mp h).1
    have distinct := ready.distinct network.data (List.mem_map_of_mem member)
    have joins : JoinsVotes state view group network.data := by
      unfold JoinsVotes
      dsimp only
      rw [dite_eq_left electra, received]
      exact ⟨same, single, distinct⟩
    exact ⟨entry, listed, computeOnChainAggregate_data same joined, received.symm ▸ selected,
      joins, result,
      mem_getAttestingIndices_computeOnChainAggregate same single distinct joined⟩
  exact ⟨body, covers, Nat.le_antisymm count covers.distinctData_le_size⟩

/-- From Electra each distinct vote costs one entry in a joinable pool. -/
theorem exists_coversPool_iff
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The proposer received every aggregate.
    (delivered : ∀ a ∈ pool, .attestation a ∈ view)
    -- Each group has compatible committees, bits and signatures.
    (ready : JoinablePool electra state pool) :
    -- A single bounded list covers all inputs.
    (∃ body, CoversPool state view pool body) ↔
      -- Equivalently, the full data values fit, counted once each.
      (pool.map (·.data)).dedup.length ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat := by
  constructor
  · rintro ⟨body, covers⟩
    exact covers.distinctData_le_size.trans (Attestations.size_le electra body)
  · intro room
    obtain ⟨body, covers, -⟩ := ready.exists_coversPool delivered room
    exact ⟨body, covers⟩

end EthLib.Consensus.Models.Network
