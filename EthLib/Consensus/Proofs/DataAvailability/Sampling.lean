module

public import EthLib.Consensus.DataAvailability.Sampling
public import EthLib.Consensus.Proofs.DataAvailability.Custody

/-!
# Proofs: the columns that a node samples

A node samples at least `SAMPLES_PER_SLOT` groups, and at least as many as it custodies.

Every custody column of a node is among the columns that it samples.

That holds whatever the fuel of each search for groups.

A node samples the sampling size's worth of columns, all distinct.

On mainnet a node with the minimum custody of 4 groups samples 8 groups, so 8 columns.

A node that custodies every group samples every column, whatever its ID and its fuel.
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

/-- Every custody column of a node is among the columns that it samples.

The two searches for groups may run with different fuel. -/
theorem custodyColumns_subset_samplingColumns {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount : UInt64} {fuel fuel' : Nat} {custody sampled : List ColumnIndex}
    (custodied : getCustodyColumns config preset nodeId custodyGroupCount fuel = .ok custody)
    (sampling : getSamplingColumns config preset nodeId custodyGroupCount fuel' = .ok sampled) :
    ∀ column ∈ custody, column ∈ sampled := by
  intro column member
  obtain ⟨groups, chosen⟩ := getCustodyColumns_groups custodied
  obtain ⟨groups', chosen'⟩ := getCustodyColumns_groups sampling
  obtain ⟨group, mem, groupColumns, found, inGroup⟩ :=
    (mem_getCustodyColumns custodied chosen column).mp member
  -- The search for more groups keeps every group that the search for fewer found.
  have kept := getCustodyGroups_mono (le_samplingSize custodyGroupCount) chosen chosen' group mem
  exact (mem_getCustodyColumns sampling chosen' column).mpr
    ⟨group, kept, groupColumns, found, inGroup⟩

/-- A column is sampled exactly when a sampled group has it. -/
theorem mem_getSamplingColumns {preset : Preset} {nodeId : NodeID} {custodyGroupCount : UInt64}
    {fuel : Nat} {sampled : List ColumnIndex} {groups : List CustodyIndex}
    (sampling : getSamplingColumns config preset nodeId custodyGroupCount fuel = .ok sampled)
    (chosen : getCustodyGroups config nodeId (samplingSize config custodyGroupCount) fuel =
      .ok groups) (column : ColumnIndex) :
    column ∈ sampled ↔ ∃ group ∈ groups, ∃ groupColumns,
      computeColumnsForCustodyGroup config preset group = .ok groupColumns ∧
        column ∈ groupColumns :=
  mem_getCustodyColumns sampling chosen column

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

/-- On mainnet, a node with the minimum custody of 4 groups samples 8 groups. -/
theorem samplingSize_mainnet_custodyRequirement :
    samplingSize Config.mainnet Config.mainnet.CUSTODY_REQUIREMENT = 8 := by
  decide

/-- On mainnet, a node with the minimum custody of 4 groups samples 8 columns. -/
theorem getSamplingColumns_mainnet_length {nodeId : NodeID} {fuel : Nat}
    {sampled : List ColumnIndex}
    (sampling : getSamplingColumns Config.mainnet Preset.mainnet nodeId
      Config.mainnet.CUSTODY_REQUIREMENT fuel = .ok sampled) :
    sampled.length = 8 :=
  (getSamplingColumns_length sampling).trans (by decide)

/-- On mainnet, a node that custodies all 128 groups samples every column.

It needs no hash for that, so the sampling succeeds whatever its ID and its fuel. -/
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

/-! ## Resuming the custody scan -/

/-- Resume a scan at the next ID with the groups found by the first part. -/
theorem custodyScan_add (nodeId : NodeID) (fuel extra : Nat) (groups : List CustodyIndex) :
    custodyScan config (fuel + extra) nodeId groups =
      custodyScan config extra (nodeId + BitVec.ofNat 256 fuel)
        (custodyScan config fuel nodeId groups) := by
  unfold custodyScan
  rw [List.range_add, List.map_append, List.foldl_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

private theorem mem_foldl_custodyGroups (group : CustodyIndex)
    (hits groups : List CustodyIndex) :
    group ∈ hits.foldl (fun acc hit => if hit ∈ acc then acc else acc ++ [hit]) groups ↔
      group ∈ groups ∨ group ∈ hits := by
  induction hits generalizing groups with
  | nil => simp
  | cons hit hits ih =>
    rw [List.foldl_cons, ih]
    split
    · rename_i seen
      constructor
      · rintro (member | member)
        · exact Or.inl member
        · exact Or.inr (List.mem_cons_of_mem _ member)
      · rintro (member | member)
        · exact Or.inl member
        · rcases List.mem_cons.mp member with rfl | later
          · exact Or.inl seen
          · exact Or.inr later
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

private theorem foldl_custodyGroups_eq_self (hits groups : List CustodyIndex)
    (seen : ∀ group ∈ hits, group ∈ groups) :
    hits.foldl (fun acc hit => if hit ∈ acc then acc else acc ++ [hit]) groups = groups := by
  induction hits with
  | nil => rfl
  | cons hit hits ih =>
    rw [List.foldl_cons]
    have headSeen := seen hit (List.mem_cons_self ..)
    simp only [headSeen, ↓reduceIte]
    exact ih fun group member => seen group (List.mem_cons_of_mem _ member)

/-- A scan of one full cycle of node IDs finds every group that a longer scan would find. -/
theorem custodyScan_min (nodeId : NodeID) (fuel : Nat) (groups : List CustodyIndex) :
    custodyScan config fuel nodeId groups =
      custodyScan config (min fuel (2 ^ 256)) nodeId groups := by
  by_cases withinCycle : fuel ≤ 2 ^ 256
  · rw [Nat.min_eq_left withinCycle]
  · have fullCycle : 2 ^ 256 ≤ fuel := Nat.le_of_lt (Nat.lt_of_not_ge withinCycle)
    rw [Nat.min_eq_right fullCycle]
    have splitFuel :
        custodyScan config fuel nodeId groups =
          custodyScan config (2 ^ 256 + (fuel - 2 ^ 256)) nodeId groups := by
      rw [Nat.add_sub_of_le fullCycle]
    rw [splitFuel, custodyScan_add]
    let seen := custodyScan config (2 ^ 256) nodeId groups
    have wrap : BitVec.ofNat 256 (2 ^ 256) = 0#256 := by decide
    rw [wrap, BitVec.add_zero]
    change ((List.range (fuel - 2 ^ 256)).map
      (fun i => groupOfId config (nodeId + BitVec.ofNat 256 i))).foldl
        (fun acc hit => if hit ∈ acc then acc else acc ++ [hit]) seen = seen
    apply foldl_custodyGroups_eq_self
    intro group member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    unfold seen custodyScan
    apply (mem_foldl_custodyGroups ..).mpr
    refine Or.inr (List.mem_map.mpr ⟨i % (2 ^ 256), List.mem_range.mpr (Nat.mod_lt _ ?_), ?_⟩)
    · decide
    · have sameId : BitVec.ofNat 256 (i % (2 ^ 256)) = BitVec.ofNat 256 i := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.mod_mod]
      rw [sameId]

end EthLib.Consensus.DataAvailability
