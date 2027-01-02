module

public import EthLib.Consensus.DataAvailability.Sampling
public import EthLib.Consensus.Proofs.DataAvailability.Custody

/-!
# Proofs: the columns that a node samples

A node samples at least `SAMPLES_PER_SLOT` groups, and at least as many as it custodies.

A node samples every column that it custodies, and every column that a smaller count samples.

That holds whatever the fuel of each search for groups.

A node samples the sampling size's worth of columns, all distinct.

On mainnet a node with the minimum custody of 4 groups samples 8 groups, so 8 columns.

The Fulu data availability sampling core specification sets 4 and 8, §Configs, Custody setting.

On mainnet, a node that custodies every group samples every column, whatever its ID and its fuel.

With one column per group, the sampled columns are the indices of the sampled groups.
-/

@[expose] public section

namespace EthLib.Consensus.DataAvailability

variable {config : Config}

/-- A node samples at least `SAMPLES_PER_SLOT` groups. -/
theorem samplesPerSlot_le_samplingSize (custodyGroupCount : UInt64) :
    config.SAMPLES_PER_SLOT ≤ samplingSize config custodyGroupCount :=
  Std.left_le_max

/-- A node samples at least the groups that it custodies. -/
theorem le_samplingSize (custodyGroupCount : UInt64) :
    custodyGroupCount ≤ samplingSize config custodyGroupCount :=
  Std.right_le_max

/-- A node with a larger custody group count samples at least as many groups. -/
theorem samplingSize_mono {custodyGroupCount custodyGroupCount' : UInt64}
    (leCount : custodyGroupCount ≤ custodyGroupCount') :
    samplingSize config custodyGroupCount ≤ samplingSize config custodyGroupCount' :=
  Std.max_le_iff.mpr ⟨samplesPerSlot_le_samplingSize custodyGroupCount',
    UInt64.le_trans leCount (le_samplingSize custodyGroupCount')⟩

/-- Every custody column of a node is among the columns that it samples.

The two searches for groups may run with different fuel. -/
theorem custodyColumns_subset_samplingColumns {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount : UInt64} {fuel fuel' : Nat} {custody sampled : List ColumnIndex}
    (custodied : getCustodyColumns config preset nodeId custodyGroupCount fuel = .ok custody)
    (sampling : getSamplingColumns config preset nodeId custodyGroupCount fuel' = .ok sampled) :
    ∀ column ∈ custody, column ∈ sampled :=
  getCustodyColumns_mono (le_samplingSize custodyGroupCount) custodied sampling

/-- A column is sampled exactly when a sampled group has it. -/
theorem mem_getSamplingColumns {preset : Preset} {nodeId : NodeID} {custodyGroupCount : UInt64}
    {fuel : Nat} {sampled : List ColumnIndex} {groups : List CustodyIndex}
    -- The node samples the columns `sampled`.
    (sampling : getSamplingColumns config preset nodeId custodyGroupCount fuel = .ok sampled)
    -- With the same fuel, it finds the groups `groups`, as many as its sampling size.
    (chosen : getCustodyGroups config nodeId (samplingSize config custodyGroupCount) fuel =
      .ok groups)
    -- The claim holds for each column.
    (column : ColumnIndex) :
    -- The column is sampled exactly when some group of `groups` has it.
    column ∈ sampled ↔ ∃ group ∈ groups, ∃ groupColumns,
      -- The columns of that group, `groupColumns`, are computed without error.
      computeColumnsForCustodyGroup config preset group = .ok groupColumns ∧
        -- They hold the column.
        column ∈ groupColumns :=
  mem_getCustodyColumns sampling chosen column

/-- A node that custodies more groups samples every column that it samples with fewer.

Both samplings must succeed, and the two searches for groups may run with different fuel. -/
theorem getSamplingColumns_mono {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount custodyGroupCount' : UInt64} {fuel fuel' : Nat}
    {sampled sampled' : List ColumnIndex} (leCount : custodyGroupCount ≤ custodyGroupCount')
    (sampling : getSamplingColumns config preset nodeId custodyGroupCount fuel = .ok sampled)
    (sampling' : getSamplingColumns config preset nodeId custodyGroupCount' fuel' = .ok sampled') :
    ∀ column ∈ sampled, column ∈ sampled' :=
  getCustodyColumns_mono (samplingSize_mono leCount) sampling sampling'

/-- A node samples `max(SAMPLES_PER_SLOT, custodyGroupCount)` groups' worth of columns.

Each group has `floor(NUMBER_OF_COLUMNS / N)` columns, where `N` is the number of groups. -/
theorem getSamplingColumns_length {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount : UInt64} {fuel : Nat} {sampled : List ColumnIndex}
    (sampling : getSamplingColumns config preset nodeId custodyGroupCount fuel = .ok sampled) :
    sampled.length = (max config.SAMPLES_PER_SLOT custodyGroupCount).toNat *
      (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat :=
  getCustodyColumns_length sampling

/-- The sampled columns of a node are distinct. -/
theorem getSamplingColumns_nodup {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount : UInt64} {fuel : Nat} {sampled : List ColumnIndex}
    (sampling : getSamplingColumns config preset nodeId custodyGroupCount fuel = .ok sampled) :
    sampled.Nodup :=
  getCustodyColumns_nodup sampling

/-- On mainnet, a node with the minimum custody of 4 groups samples 8 groups.

The Fulu data availability sampling core specification sets 4 and 8, §Configs, Custody setting. -/
theorem samplingSize_mainnet_custodyRequirement :
    samplingSize Config.mainnet Config.mainnet.CUSTODY_REQUIREMENT = 8 := by
  decide

/-- On mainnet, a node with the minimum custody of 4 groups samples 8 columns.

The Fulu data availability sampling core specification sets 4 and 8, §Configs, Custody setting. -/
theorem getSamplingColumns_mainnet_length {nodeId : NodeID} {fuel : Nat}
    {sampled : List ColumnIndex}
    (sampling : getSamplingColumns Config.mainnet Preset.mainnet nodeId
      Config.mainnet.CUSTODY_REQUIREMENT fuel = .ok sampled) :
    sampled.length = 8 :=
  (getSamplingColumns_length sampling).trans (by decide)

/-- On mainnet, a node that custodies all 128 groups samples every column.

It needs no hash for that, so the sampling succeeds whatever its ID and its fuel.

The Fulu data availability sampling core specification sets 128 groups.

It sets them in §Configs, Custody setting. -/
theorem getSamplingColumns_mainnet_all (nodeId : NodeID) (fuel : Nat) :
    ∃ sampled, getSamplingColumns Config.mainnet Preset.mainnet nodeId 128 fuel = .ok sampled ∧
      ∀ column : ColumnIndex, column ∈ sampled ↔ column.toNat < 128 := by
  -- The sampling size is 128, every group, which the search gives with no hash.
  have every : samplingSize Config.mainnet 128 = Config.mainnet.NUMBER_OF_CUSTODY_GROUPS := by
    decide
  have chosen := getCustodyGroups_all (config := Config.mainnet) nodeId fuel
  rw [← every] at chosen
  obtain ⟨sampled, sampling⟩ := getCustodyColumns_exists_ok (preset := Preset.mainnet) chosen
  refine ⟨sampled, sampling, fun column => ?_⟩
  -- Each of the 128 groups has one column, the column of its own index.
  have groups : Config.mainnet.NUMBER_OF_CUSTODY_GROUPS.toNat = 128 := by decide
  have width :
      (Preset.mainnet.NUMBER_OF_COLUMNS / Config.mainnet.NUMBER_OF_CUSTODY_GROUPS).toNat = 1 := by
    decide
  rw [mem_getSamplingColumns sampling chosen column]
  constructor
  · rintro ⟨group, _, groupColumns, found, member⟩
    have := (mem_computeColumnsForCustodyGroup found column).mp member
    rw [groups, width] at this
    omega
  · intro below
    have inRange : column < Config.mainnet.NUMBER_OF_CUSTODY_GROUPS :=
      UInt64.lt_iff_toNat_lt.mpr (by rw [groups]; exact below)
    have found : computeColumnsForCustodyGroup Config.mainnet Preset.mainnet column =
        .ok ((List.range
          (Preset.mainnet.NUMBER_OF_COLUMNS / Config.mainnet.NUMBER_OF_CUSTODY_GROUPS).toNat).map
            fun i => Config.mainnet.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + column) := by
      simp only [computeColumnsForCustodyGroup, inRange, ↓reduceIte]
    refine ⟨column, ?_, _, found, ?_⟩
    · rw [every]
      exact List.mem_map.mpr ⟨column.toNat, List.mem_range.mpr (by rw [groups]; exact below),
        UInt64.ofNat_toNat⟩
    · rw [mem_computeColumnsForCustodyGroup found column, groups, width]
      omega

/-- Sampling fails with exactly the error of the choice of the groups at the sampling size. -/
theorem getSamplingColumns_eq_error_iff {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount : UInt64} {fuel : Nat} {e : CustodyError} :
    getSamplingColumns config preset nodeId custodyGroupCount fuel = .error e ↔
      getCustodyGroups config nodeId (samplingSize config custodyGroupCount) fuel =
        .error e :=
  getCustodyColumns_eq_error_iff

/-- With one column per custody group, the sampled columns are the sampled groups, in order. -/
theorem getSamplingColumns_eq_getCustodyGroups {preset : Preset}
    -- Each custody group holds one column.
    (width : (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat = 1)
    -- The node, its custody group count and the fuel of the search for groups.
    (nodeId : NodeID) (custodyGroupCount : UInt64) (fuel : Nat) :
    -- Sampling gives the result of the search for groups at the sampling size.
    getSamplingColumns config preset nodeId custodyGroupCount fuel =
      getCustodyGroups config nodeId (samplingSize config custodyGroupCount) fuel := by
  cases chosen : getCustodyGroups config nodeId (samplingSize config custodyGroupCount) fuel with
  | error e => exact getSamplingColumns_eq_error_iff.mpr chosen
  | ok groups =>
    obtain ⟨columns, made⟩ := getCustodyColumns_exists_ok (preset := preset) chosen
    rw [getSamplingColumns, made, getCustodyColumns_eq made chosen, width, ← List.flatMap_def]
    simp [List.range_one]

/-- Sampling succeeds exactly in two cases, where `s` is the sampling size.

Either `s` is the number of groups.

Or it is below, and the scan of all the fuel finds at least `s` groups. -/
theorem exists_getSamplingColumns_eq_ok_iff {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount : UInt64} {fuel : Nat} :
    (∃ sampled, getSamplingColumns config preset nodeId custodyGroupCount fuel = .ok sampled) ↔
      samplingSize config custodyGroupCount = config.NUMBER_OF_CUSTODY_GROUPS ∨
        samplingSize config custodyGroupCount < config.NUMBER_OF_CUSTODY_GROUPS ∧
          (samplingSize config custodyGroupCount).toNat ≤
            (custodyScan config fuel nodeId []).length :=
  exists_getCustodyColumns_eq_ok_iff.trans exists_getCustodyGroups_eq_ok_iff

/-- Below `NUMBER_OF_CUSTODY_GROUPS` samples, the sampling fuel also finds the custody columns. -/
theorem exists_getCustodyColumns_eq_ok_of_getSamplingColumns {preset : Preset}
    {nodeId : NodeID} {custodyGroupCount : UInt64} {fuel : Nat} {sampled : List ColumnIndex}
    (fewer : config.SAMPLES_PER_SLOT < config.NUMBER_OF_CUSTODY_GROUPS)
    (sampling : getSamplingColumns config preset nodeId custodyGroupCount fuel = .ok sampled) :
    ∃ custody, getCustodyColumns config preset nodeId custodyGroupCount fuel = .ok custody := by
  obtain ⟨groups, found⟩ := getCustodyColumns_groups sampling
  refine exists_getCustodyColumns_eq_ok_iff.mpr
    (exists_getCustodyGroups_eq_ok_of_le (le_samplingSize custodyGroupCount) (fun all => ?_) found)
  -- Only the custody count can make the sampling size reach the number of groups.
  rw [samplingSize, UInt64.max_def] at all ⊢
  split at all
  · next atLeast => rw [ite_eq_left atLeast]
  · exact absurd all (UInt64.ne_of_lt fewer)

end EthLib.Consensus.DataAvailability
