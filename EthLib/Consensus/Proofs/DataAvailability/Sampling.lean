module

public import EthLib.Consensus.DataAvailability.Sampling
public import EthLib.Consensus.Proofs.DataAvailability.Custody

/-!
# Proofs: the columns that a node samples

A node samples at least `SAMPLES_PER_SLOT` groups and includes all its custody columns.

The column proofs give the size and distinctness of the sample.

The search proofs give the exact result for a given fuel.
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

/-! ## Exact fuel for the custody search -/

/-- The groups found by scanning all `fuel` IDs from `id`, with wraparound.

The scan keeps the initial groups and appends each new group on its first occurrence. -/
def custodyScan (config : Config) (fuel : Nat) (id : NodeID) (groups : List CustodyIndex) :
    List CustodyIndex :=
  ((List.range fuel).map fun i => groupOfId config (id + BitVec.ofNat 256 i)).foldl
    (fun acc group => if group ∈ acc then acc else acc ++ [group]) groups

private theorem custodyScan_succ (fuel : Nat) (id : NodeID) (groups : List CustodyIndex) :
    custodyScan config (fuel + 1) id groups =
      custodyScan config fuel (id + 1)
        (if groupOfId config id ∈ groups then groups else groups ++ [groupOfId config id]) := by
  have shift (i : Nat) :
      id + BitVec.ofNat 256 (i + 1) = (id + 1) + BitVec.ofNat 256 i := by
    rw [BitVec.add_assoc]
    congr 1
    rw [show (1 : BitVec 256) = BitVec.ofNat 256 1 from rfl, ← BitVec.ofNat_add,
      Nat.add_comm 1 i]
  unfold custodyScan
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have scan :
      (List.range fuel).map
        ((fun i => groupOfId config (id + BitVec.ofNat 256 i)) ∘ Nat.succ) =
      (List.range fuel).map (fun i => groupOfId config ((id + 1) + BitVec.ofNat 256 i)) := by
    apply List.map_congr_left
    intro i _
    exact congrArg (groupOfId config) (shift i)
  have head : id + BitVec.ofNat 256 0 = id := by simp
  rw [scan]
  simp only [List.foldl_cons, head]

private theorem prefix_custodyScan (fuel : Nat) (id : NodeID) (groups : List CustodyIndex) :
    groups <+: custodyScan config fuel id groups := by
  induction fuel generalizing id groups with
  | zero => exact List.prefix_refl _
  | succ fuel ih =>
    rw [custodyScan_succ]
    split
    · exact ih (id + 1) groups
    · exact (List.prefix_append groups [groupOfId config id]).trans (ih (id + 1) _)

/-- The search succeeds when the full scan finds at least `count` groups.

It returns the first `count` groups, or the initial list if that list already suffices.

If the search fails, the error gives the number of groups found by the full scan. -/
theorem collectGroups_eq_custodyScan {count fuel : Nat} {id : NodeID}
    {groups : List CustodyIndex} :
    collectGroups config count fuel id groups =
      if count ≤ (custodyScan config fuel id groups).length then
        .ok (if count ≤ groups.length then groups
          else (custodyScan config fuel id groups).take count)
      else .error (.outOfFuel (custodyScan config fuel id groups).length count) := by
  induction fuel generalizing id groups with
  | zero =>
    by_cases enough : count ≤ groups.length <;> simp [collectGroups, custodyScan, enough]
  | succ fuel ih =>
    by_cases enough : count ≤ groups.length
    · obtain ⟨tail, appended⟩ := prefix_custodyScan (config := config) (fuel + 1) id groups
      have found : count ≤ (custodyScan config (fuel + 1) id groups).length := by
        rw [← appended, List.length_append]
        omega
      rw [collectGroups]
      simp only [enough, found, ↓reduceIte]
    · let next := if groupOfId config id ∈ groups then groups
        else groups ++ [groupOfId config id]
      rw [collectGroups]
      simp only [enough, ↓reduceIte]
      change collectGroups config count fuel (id + 1) next =
        if count ≤ (custodyScan config (fuel + 1) id groups).length then
          .ok ((custodyScan config (fuel + 1) id groups).take count)
        else .error (.outOfFuel (custodyScan config (fuel + 1) id groups).length count)
      rw [custodyScan_succ]
      change collectGroups config count fuel (id + 1) next =
        if count ≤ (custodyScan config fuel (id + 1) next).length then
          .ok ((custodyScan config fuel (id + 1) next).take count)
        else .error (.outOfFuel (custodyScan config fuel (id + 1) next).length count)
      rw [ih]
      by_cases reached : count ≤ next.length
      · have step : next.length ≤ groups.length + 1 := by
          unfold next
          split
          · omega
          · simp
        have exactLength : count = next.length := by omega
        obtain ⟨tail, appended⟩ := prefix_custodyScan (config := config) fuel (id + 1) next
        simp only [reached, ↓reduceIte]
        rw [← appended, exactLength, List.take_left' rfl]
      · simp only [reached, ↓reduceIte]

/-- At a count below the total, the sorted groups and the fuel error are given by the scan. -/
theorem getCustodyGroups_eq_custodyScan {id : NodeID} {count : UInt64} {fuel : Nat}
    (search : count < config.NUMBER_OF_CUSTODY_GROUPS) :
    getCustodyGroups config id count fuel =
      if count.toNat ≤ (custodyScan config fuel id []).length then
        .ok (((custodyScan config fuel id []).take count.toNat).mergeSort)
      else .error (.outOfFuel (custodyScan config fuel id []).length count.toNat) := by
  have notAbove : ¬ config.NUMBER_OF_CUSTODY_GROUPS < count :=
    UInt64.not_lt.mpr (UInt64.le_of_lt search)
  have notAll : count ≠ config.NUMBER_OF_CUSTODY_GROUPS :=
    UInt64.ne_of_lt search
  rw [getCustodyGroups]
  simp only [notAbove, notAll, ↓reduceIte, collectGroups_eq_custodyScan]
  by_cases enough : count.toNat ≤ (custodyScan config fuel id []).length
  · simp only [enough, ↓reduceIte]
    by_cases zero : count.toNat = 0
    · simp [zero, Except.map]
    · have notEnough : ¬ count.toNat ≤ ([] : List CustodyIndex).length := by
        simpa using zero
      simp only [notEnough, ↓reduceIte, Except.map]
  · simp only [enough, ↓reduceIte, Except.map]

/-- Custody column selection returns exactly the error of its group search. -/
theorem getCustodyColumns_error_iff {preset : Preset} {nodeId : NodeID}
    {count : UInt64} {fuel : Nat} {e : CustodyError} :
    getCustodyColumns config preset nodeId count fuel = .error e ↔
      getCustodyGroups config nodeId count fuel = .error e := by
  constructor
  · intro hcol
    cases hg : getCustodyGroups config nodeId count fuel with
    | error e' =>
      have : e = e' := by
        simp only [getCustodyColumns, hg, bind, Except.bind] at hcol
        exact (Except.error.inj hcol).symm
      rw [this]
    | ok groups =>
      obtain ⟨columns, hok⟩ := getCustodyColumns_exists_ok (config := config) hg
      rw [hok] at hcol
      cases hcol
  · intro hg
    simp only [getCustodyColumns, hg, bind, Except.bind]

/-- Sampling returns exactly the error of the group search at the sampling size. -/
theorem getSamplingColumns_error_iff {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount : UInt64} {fuel : Nat} {e : CustodyError} :
    getSamplingColumns config preset nodeId custodyGroupCount fuel = .error e ↔
      getCustodyGroups config nodeId (samplingSize config custodyGroupCount) fuel =
        .error e :=
  getCustodyColumns_error_iff

/-- Below the full custody count, sampling succeeds exactly when the scan finds enough groups. -/
theorem getSamplingColumns_ok_iff_custodyScan {preset : Preset} {nodeId : NodeID}
    {custodyGroupCount : UInt64} {fuel : Nat}
    (search : samplingSize config custodyGroupCount < config.NUMBER_OF_CUSTODY_GROUPS) :
    (∃ columns, getSamplingColumns config preset nodeId custodyGroupCount fuel = .ok columns) ↔
      (samplingSize config custodyGroupCount).toNat ≤
        (custodyScan config fuel nodeId []).length := by
  have result := getCustodyGroups_eq_custodyScan (id := nodeId) (fuel := fuel) search
  by_cases enough : (samplingSize config custodyGroupCount).toNat ≤
      (custodyScan config fuel nodeId []).length
  · simp only [enough, ↓reduceIte] at result
    exact ⟨fun _ => enough, fun _ => getCustodyColumns_exists_ok result⟩
  · simp only [enough, ↓reduceIte] at result
    refine ⟨?_, fun h => absurd h enough⟩
    rintro ⟨_, selected⟩
    obtain ⟨_, found⟩ := getCustodyColumns_groups selected
    rw [result] at found
    cases found

end EthLib.Consensus.DataAvailability
