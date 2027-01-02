module

public import EthLib.Consensus.Proofs.DataAvailability.Custody
public import EthLib.Consensus.Proofs.DataAvailability.Sampling
public import EthLib.Consensus.Proofs.ForkChoice.Sampling
public import EthLib.Consensus.Proofs.Gossip.CrossSeed
import EthLib.Base.Proofs.MapM

/-!
# Proofs: published columns and Gloas payload envelopes

A sender rebuilds [PeerDAS] columns and publishes the fresh ones on its subscribed subnets.

For a known [Gloas] block with blobs, the handler checks column coverage before validating bodies.

These theorems show when unavailable columns are reported and when the full result is preserved.

[PeerDAS]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7594.md#specification
[Gloas]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

@[expose] public section

open EthLib.Consensus EthLib.Consensus.DataAvailability EthLib.Consensus.Store

namespace EthLib.Consensus.DataAvailability

open EthLib.Base

variable {config : Config} {preset : Preset}

/-- With one column per custody group, sampling returns the custody group indices in order. -/
theorem getSamplingColumns_eq_getCustodyGroups
    -- Each custody group holds one column.
    (width : (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat = 1)
    -- Node identifier, requested custody count and search fuel.
    (nodeId : NodeID) (count : UInt64) (fuel : Nat) :
    -- Sampling returns the same result as the custody group search at the sampling size.
    getSamplingColumns config preset nodeId count fuel =
      getCustodyGroups config nodeId (samplingSize config count) fuel := by
  cases chosen : getCustodyGroups config nodeId (samplingSize config count) fuel with
  | error e => exact getSamplingColumns_eq_error_iff.mpr chosen
  | ok groups =>
    obtain ⟨columns, made⟩ := getCustodyColumns_exists_ok (preset := preset) chosen
    rw [getSamplingColumns, made, getCustodyColumns_eq made chosen, width, ← List.flatMap_def]
    simp [List.range_one]

/-- When each group has one column and subnets cover all groups, subnet IDs equal column indices. -/
theorem mapM_computeSubnetForDataColumnSidecar_of_getSamplingColumns
    {nodeId : NodeID} {count : UInt64} {fuel : Nat} {sampled : List ColumnIndex}
    -- Each custody group holds one column.
    (width : (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat = 1)
    -- There are at least as many subnets as custody groups.
    (enough : config.NUMBER_OF_CUSTODY_GROUPS ≤ config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- Sampling succeeds with `sampled`.
    (sampling : getSamplingColumns config preset nodeId count fuel = .ok sampled) :
    -- Computing the subnet for each sampled column returns the same indices in order.
    sampled.mapM (computeSubnetForDataColumnSidecar config) = .ok sampled := by
  rw [getSamplingColumns_eq_getCustodyGroups width] at sampling
  have each : ∀ column ∈ sampled, computeSubnetForDataColumnSidecar config column =
      .ok column := by
    intro column member
    have below := UInt64.lt_of_lt_of_le ((getCustodyGroups_ok sampling).2.2 column member) enough
    have nonzero := UInt64.pos_iff_ne_zero.mp (UInt64.lt_of_le_of_lt UInt64.zero_le below)
    simp [computeSubnetForDataColumnSidecar, nonzero, UInt64.mod_eq_of_lt below, pure, Except.pure]
  simpa only [List.map_id] using EthLib.Base.mapM_eq_ok_map (g := id) each

end EthLib.Consensus.DataAvailability

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset} {fork : Fork} {config : Config} {nodeId : NodeID}
  {count : UInt64} {fuel : Nat} {groups : List CustodyIndex}
  {adjust : BlockSources preset fork → BlockSources preset fork}

/-- Sampling prepends the custody group indices to each root's requests. -/
private theorem adjust_eq_of_withSampling
    (width : (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat = 1)
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups) :
    adjust = fun sources =>
      { sources with sampled := fun root => groups ++ sources.sampled root } := by
  obtain ⟨sampled, found, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  rw [DataAvailability.getSamplingColumns_eq_getCustodyGroups width, chosen,
    Except.ok.injEq] at found
  rw [found]

open EthLib.Cryptography.Kzg

/-- Which columns a Gloas rebuild produces. -/
private theorem indices_and_root_of_rebuild {preset : Preset} {fork : Fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {seed : DataColumnSidecar preset fork}
    {rows : List (Array Cell × Array KZGProof)} {sidecars : List (DataColumnSidecar preset fork)}
    -- The rebuild succeeds on `rows`.
    (built : getDataColumnSidecarsFromColumnSidecar seed rows = .ok sidecars) :
    -- The rebuilt indices are duplicate-free, keep the seed root and fill the column range.
    (sidecars.map (·.index)).Nodup ∧
      (∀ s ∈ sidecars, s.beaconBlockRoot gloas = seed.beaconBlockRoot gloas) ∧
      ∀ i, (∃ s ∈ sidecars, s.index = i) ↔
        rows.isEmpty = false ∧ i < preset.NUMBER_OF_COLUMNS := by
  let fields := fun s : DataColumnSidecar preset fork => (s.index, s.beaconBlockRoot gloas)
  unfold getDataColumnSidecarsFromColumnSidecar getDataColumnSidecars at built
  dsimp only at built
  have late : ¬fork < .glamsterdam := Nat.not_lt_of_le gloas
  rw [dite_eq_right late] at built
  split at built
  · rename_i empty
    cases built
    simp [empty]
  rename_i nonempty
  have columns : sidecars.map fields = (List.range preset.NUMBER_OF_COLUMNS.toNat).map
      fun i => (i.toUInt64, seed.beaconBlockRoot gloas) := by
    refine map_of_mapM_ok ?_ built
    intro i s made
    obtain ⟨_, _, made⟩ := bind_ok_iff.mp made
    obtain ⟨_, _, made⟩ := bind_ok_iff.mp made
    split at made
    · split at made <;> cases made
      rfl
    · cases made
  have indices := congrArg (List.map Prod.fst) columns
  simp only [List.map_map, Function.comp_def, fields] at indices
  have fits {i : Nat} (member : i ∈ List.range preset.NUMBER_OF_COLUMNS.toNat) :
      i.toUInt64.toNat = i :=
    Uint64.toNat_toUInt64 (Nat.lt_trans (List.mem_range.mp member) (UInt64.toNat_lt _))
  refine ⟨?_, ?_, ?_⟩
  · rw [indices]
    apply List.pairwise_map.mpr
    refine List.nodup_range.imp_of_mem fun left right different same => different ?_
    exact (fits left).symm.trans ((congrArg UInt64.toNat same).trans (fits right))
  · intro s member
    have named := List.mem_map_of_mem (f := fields) member
    rw [columns, List.mem_map] at named
    obtain ⟨_, _, same⟩ := named
    exact (Prod.mk.inj same.symm).2
  · intro i
    rw [← List.mem_map (f := fun s : DataColumnSidecar preset fork => s.index), indices,
      List.mem_map, UInt64.lt_iff_toNat_lt]
    constructor
    · rintro ⟨j, inside, rfl⟩
      rw [fits inside]
      exact ⟨Bool.eq_false_iff.mpr nonempty, List.mem_range.mp inside⟩
    · rintro ⟨_, inside⟩
      exact ⟨i.toNat, List.mem_range.mpr inside, by simp⟩

variable {preset : Preset} {fork : Fork} {config : Config} {root : Root}
variable {sidecars : List (DataColumnSidecar preset fork)} {requested : List ColumnIndex}
variable {received : Array (DataColumnSidecar preset fork)}
variable {sources : BlockSources preset fork}
variable {inbox : Root → Option (Array (DataColumnSidecar preset fork))}

/-- At requested indices the availability check reads every body regardless of order. -/
private theorem sampledColumnsAvailable_eq_of_mem_iff
    {commitments : BlobKZGCommitments preset fork}
    (full : sources.columns root = some sidecars.toArray)
    (sent : inbox root = some received)
    (same : ∀ s, s.index ∈ requested → (s ∈ received ↔ s ∈ sidecars)) :
    sampledColumnsAvailable config { sources with columns := inbox } root commitments requested =
      sampledColumnsAvailable config sources root commitments requested := by
  have covers : (requested.all fun column => received.any (·.index == column)) =
      (requested.all fun column => sidecars.toArray.any (·.index == column)) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Array.any_eq_true', List.mem_toArray, beq_iff_eq]
    constructor
    · intro enough c member
      obtain ⟨s, built, rfl⟩ := enough c member
      exact ⟨s, (same s member).mp built, rfl⟩
    · intro enough c member
      obtain ⟨s, built, rfl⟩ := enough c member
      exact ⟨s, (same s member).mpr built, rfl⟩
  have valid : columnsValid config sources.setup root
        (received.filter fun s => requested.contains s.index)
        (fun _ => commitments : Since .glamsterdam fork _) =
      columnsValid config sources.setup root
        (sidecars.toArray.filter fun s => requested.contains s.index)
        (fun _ => commitments : Since .glamsterdam fork _) := by
    rw [Bool.eq_iff_iff]
    refine Store.columnsValid_iff.trans (Iff.trans ?_ Store.columnsValid_iff.symm)
    simp only [Array.mem_filter, List.mem_toArray, List.contains_iff_mem]
    have mem (s : DataColumnSidecar preset fork) :
        s ∈ received ∧ s.index ∈ requested ↔ s ∈ sidecars ∧ s.index ∈ requested :=
      and_congr_left (same s)
    simp only [mem]
  simp only [sampledColumnsAvailable, full, sent, covers, valid]

namespace Store

variable {store : Store preset fork} {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
  {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}

/-- For a bid with blobs, unavailable columns mean exactly that a requested index is missing. -/
theorem onExecutionPayloadEnvelope_eq_columnsUnavailable_iff
    -- The store knows the block.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The bid commits to at least one blob.
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    -- The source answers for this block.
    (answer : sources.columns signed.message.beaconBlockRoot = some received) :
    -- Left: the handler reports unavailable columns for this block.
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
        .error (.columnsUnavailable signed.message.beaconBlockRoot) ↔
    -- Right: some requested index has no sidecar in the response.
    ∃ column ∈ sources.sampled signed.message.beaconBlockRoot,
      ∀ s ∈ received, s.index ≠ column := by
  simp [onExecutionPayloadEnvelope, blockState_ok_iff.mpr found, ok_bind,
    bind_eq_error_iff, mapError_eq_error_iff, pure_eq_ok, validatePayloadData,
    isSampledPayloadDataAvailable, sampledColumnsAvailable, answer,
    Array.forall_mem_iff_forall_getElem, mt Array.size_eq_zero_iff.mpr blobs,
    throw_eq_error, error_bind]

/-- If both responses give the same sidecars at requested indices, the results agree. -/
private theorem onExecutionPayloadEnvelope_of_same_columns
    -- The store knows the block.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The first source gives the full batch.
    (full : sources.columns signed.message.beaconBlockRoot = some sidecars.toArray)
    -- The second source also answers for this block.
    (answer : inbox signed.message.beaconBlockRoot = some received)
    -- At requested indices both responses include the same sidecars.
    (same : ∀ s, s.index ∈ sources.sampled signed.message.beaconBlockRoot →
      (s ∈ received ↔ s ∈ sidecars)) :
    -- Both sources produce the same envelope handler result.
    store.onExecutionPayloadEnvelope config checks { sources with columns := inbox } gloas signed =
      store.onExecutionPayloadEnvelope config checks sources gloas signed := by
  have eq := sampledColumnsAvailable_eq_of_mem_iff (config := config)
    (commitments := (state.latestExecutionPayloadBid gloas).blobKzgCommitments) full answer same
  simp only [onExecutionPayloadEnvelope, blockState_ok_iff.mpr found, bind, Except.bind,
    validatePayloadData, isSampledPayloadDataAvailable, eq]

open EthLib.Networking.Gossip (SubnetID)

/-- Characterizes when published PeerDAS columns preserve the full Gloas envelope result. -/
theorem onExecutionPayloadEnvelope_of_published_columns
    -- The fork is Gloas or later.
    {preset : Preset} {fork : Fork} {config : Config} {gloas : .glamsterdam ≤ fork}
    {store : Store preset fork} {state : BeaconState preset fork} {checks : SignatureChecks}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    {sources : BlockSources preset fork}
    {received : Array (DataColumnSidecar preset fork)}
    {inbox : Root → Option (Array (DataColumnSidecar preset fork))}
    {nodeId : NodeID} {count : UInt64} {fuel : Nat} {groups : List CustodyIndex}
    {adjust : BlockSources preset fork → BlockSources preset fork}
    {seed : DataColumnSidecar preset fork} {rows : List (Array Cell × Array KZGProof)}
    {sidecars : List (DataColumnSidecar preset fork)}
    {subscribed : List SubnetID} {seen seen' : Seen}
    {published : List (SubnetID × DataColumnSidecar preset fork)}
    -- Each custody group holds one column.
    (width : (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat = 1)
    -- Every column index fits below the subnet count.
    (subnets : preset.NUMBER_OF_COLUMNS ≤ config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- The receiver chooses the larger of its custody count and the sampling minimum.
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups)
    -- Fork choice adds its sampling columns to the source requests.
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    -- The store knows the block.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The bid commits to at least one blob.
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    -- The sender starts from a column with the root of the block in the envelope.
    (block : seed.beaconBlockRoot gloas = signed.message.beaconBlockRoot)
    -- The sender builds the batch from its rows.
    (built : getDataColumnSidecarsFromColumnSidecar seed rows = .ok sidecars)
    -- The sender imports the batch with its own subscriptions and seen keys.
    (imported : importBuiltDataColumnSidecars config subscribed seen sidecars =
      .ok (published, seen'))
    -- The first source gives the full rebuilt batch.
    (full : sources.columns signed.message.beaconBlockRoot = some sidecars.toArray)
    -- The second source answers for this block.
    (answer : inbox signed.message.beaconBlockRoot = some received)
    -- At requested indices the second source returns the published sidecars in any order.
    (sent : ∀ s, s.index ∈ (adjust sources).sampled signed.message.beaconBlockRoot →
      (s ∈ received ↔ s ∈ published.map Prod.snd)) :
    -- If every requested column is built, unseen and subscribed, the full result survives.
    if (groups ++ sources.sampled signed.message.beaconBlockRoot).all fun column =>
        !rows.isEmpty && decide (column < preset.NUMBER_OF_COLUMNS) &&
          !seen.dataColumnSidecarRoots.contains (signed.message.beaconBlockRoot, column) &&
            subscribed.contains column then
      store.onExecutionPayloadEnvelope config checks
          { adjust sources with columns := inbox } gloas signed =
        store.onExecutionPayloadEnvelope config checks (adjust sources) gloas signed ∧
      store.onExecutionPayloadEnvelope config checks
          { adjust sources with columns := inbox } gloas signed ≠
        .error (.columnsUnavailable signed.message.beaconBlockRoot)
    else
      store.onExecutionPayloadEnvelope config checks
          { adjust sources with columns := inbox } gloas signed =
        .error (.columnsUnavailable signed.message.beaconBlockRoot) := by
  obtain ⟨distinct, roots, indices⟩ := indices_and_root_of_rebuild gloas built
  let keep := fun column : ColumnIndex =>
    !seen.dataColumnSidecarRoots.contains (signed.message.beaconBlockRoot, column) &&
      subscribed.contains column
  have posted (s : DataColumnSidecar preset fork) :
      s ∈ published.map Prod.snd ↔ s ∈ sidecars ∧ keep s.index = true := by
    rw [List.mem_map]
    have topic (member : s ∈ sidecars) :
        s.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT = s.index := by
      have inside := ((indices _).mp ⟨s, member, rfl⟩).2
      exact UInt64.mod_eq_of_lt (UInt64.lt_of_lt_of_le inside subnets)
    have fresh (member : s ∈ sidecars) : keep s.index = true ↔
        seen.containsDataColumnSidecar s = false ∧
          s.index % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT ∈ subscribed := by
      simp [Seen.containsDataColumnSidecar, gloas, roots _ member, block, keep, topic member]
    constructor
    · rintro ⟨⟨subnet, sidecar⟩, publishedOn, rfl⟩
      obtain ⟨member, unseen, rfl, joined⟩ := mem_importBuilt_published imported publishedOn
      exact ⟨member, (fresh member).mpr ⟨unseen, joined⟩⟩
    · rintro ⟨member, active⟩
      obtain ⟨unseen, joined⟩ := (fresh member).mp active
      obtain ⟨before, after, parts⟩ := List.append_of_mem member
      have indices : sidecars.Pairwise fun a b => a.index ≠ b.index :=
        List.pairwise_map.mp distinct
      rw [parts, List.pairwise_append] at indices
      refine ⟨_, mem_importBuilt_published_of_new imported parts unseen ?_ joined, rfl⟩
      intro earlier there
      have different := indices.2.2 earlier there s (List.mem_cons_self ..)
      simp [sameDataColumnSidecarKey, gloas, Ne.symm different]
  let requested := groups ++ sources.sampled signed.message.beaconBlockRoot
  rw [adjust_eq_of_withSampling width selected chosen] at sent ⊢
  simp only [posted] at sent
  let adjusted := { sources with sampled := fun root => groups ++ sources.sampled root }
  have missing := onExecutionPayloadEnvelope_eq_columnsUnavailable_iff
    (sources := { adjusted with columns := inbox }) (checks := checks) (config := config)
    found blobs answer
  have delivered (i) (wanted : i ∈ requested) :
      (∃ s ∈ received, s.index = i) ↔
        rows.isEmpty = false ∧ i < preset.NUMBER_OF_COLUMNS ∧ keep i = true := by
    constructor
    · rintro ⟨s, got, rfl⟩
      obtain ⟨built, kept⟩ := (sent s wanted).mp got
      obtain ⟨nonempty, inside⟩ := (indices _).mp ⟨s, built, rfl⟩
      exact ⟨nonempty, inside, kept⟩
    · rintro ⟨nonempty, inside, kept⟩
      obtain ⟨s, built, rfl⟩ := (indices i).mpr ⟨nonempty, inside⟩
      exact ⟨s, (sent s wanted).mpr ⟨built, kept⟩, rfl⟩
  dsimp only
  split
  · rename_i complete
    have every : ∀ i ∈ requested,
        rows.isEmpty = false ∧ i < preset.NUMBER_OF_COLUMNS ∧ keep i = true := by
      simpa only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        and_assoc, requested, keep] using complete
    constructor
    · refine onExecutionPayloadEnvelope_of_same_columns (sources := adjusted) found full answer ?_
      intro s wanted
      simp only [sent s wanted, (every s.index wanted).2.2, and_true]
    · intro failed
      obtain ⟨i, wanted, absent⟩ := missing.mp failed
      obtain ⟨s, member, same⟩ := (delivered i wanted).mpr (every i wanted)
      exact absent s member same
  · rename_i incomplete
    apply missing.mpr
    obtain ⟨i, wanted, lost⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr incomplete)
    refine ⟨i, wanted, ?_⟩
    intro s member same
    have served := (delivered i wanted).mp ⟨s, member, same⟩
    apply lost
    simpa only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc, keep]
      using served

end Store

end EthLib.Consensus
