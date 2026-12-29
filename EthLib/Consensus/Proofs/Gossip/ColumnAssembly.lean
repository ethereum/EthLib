module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Gossip.ColumnAssembly
public import EthLib.Consensus.Proofs.DataAvailability.Column
public import EthLib.Consensus.Proofs.Gossip.CrossSeed

/-!
# Coverage and provenance of a Gloas column assembled from partial messages

Each output position gets its cell and proof from the same accepted message.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Kzg Networking.Gossip
open DataAvailability (ColumnIndex)

variable {preset : Preset} {fork : Fork} {setup : TrustedSetup} {store : Store preset fork}
  {gloas : .glamsterdam ≤ fork} {group : PartialDataColumnGroupID fork} {index : ColumnIndex}
  {parts : List (AcceptedColumnPart setup store gloas)} {block : BeaconBlock preset fork}
  {sidecar : DataColumnSidecar preset fork} {i : Nat}

/-- The message names the requested block, slot and column. -/
def AcceptedColumnPart.Matches (part : AcceptedColumnPart setup store gloas)
    (group : PartialDataColumnGroupID fork) (index : ColumnIndex) : Prop :=
  part.group.beaconBlockRoot = group.beaconBlockRoot ∧
    part.group.slot gloas = group.slot gloas ∧ part.index = index

/-- Each entry reads all three lists of one matching message at the same offset. -/
theorem mem_columnEntries_iff {cell : Cell} {proof : KZGProof} :
    -- Position i carries this pair.
    (i, cell, proof) ∈ columnEntries group index parts ↔
      -- A message in the input has the requested key.
      ∃ part ∈ parts, part.Matches group index ∧
        -- Offset k names blob i.
        ∃ k : Nat, part.sidecar.blobIndices[k]? = some i ∧
          -- The cell is at k.
          part.sidecar.partialColumn.data[k]? = some cell ∧
          -- Its proof is at k too.
          part.sidecar.kzgProofs.data[k]? = some proof := by
  simp only [columnEntries, List.mem_flatMap, AcceptedColumnPart.Matches]
  refine exists_congr fun part => and_congr_right fun _ => ?_
  split
  · rename_i same
    simp only [same, true_and, List.mem_iff_getElem?, List.getElem?_zip_eq_some,
      Array.getElem?_toList]
  · rename_i other
    simp [other]

/-- Looking up a pair succeeds exactly when a matching message sets its bit. -/
private theorem lookup_columnEntries_isSome_iff :
    ((columnEntries group index parts).lookup i).isSome ↔
      ∃ part ∈ parts, part.Matches group index ∧
        part.sidecar.cellsPresentBitmap.bits[i]? = some true := by
  rw [List.lookup_isSome_iff]
  constructor
  · rintro ⟨⟨j, cell, proof⟩, mem, eq⟩
    change (i == j) = true at eq
    obtain ⟨part, member, same, k, pos, _⟩ := mem_columnEntries_iff.mp mem
    refine ⟨part, member, same, PartialDataColumnSidecar.mem_blobIndices_iff.mp ?_⟩
    exact Array.mem_iff_getElem?.mpr ⟨k, by rwa [beq_iff_eq.mp eq]⟩
  · rintro ⟨part, member, same, bit⟩
    obtain ⟨k, pos⟩ := Array.mem_iff_getElem?.mp
      (PartialDataColumnSidecar.mem_blobIndices_iff.mpr bit)
    -- The first check of partial gossip gives both lengths, so neither zip loses this bit.
    have accepted := part.accepted
    unfold validateGloasPartialDataColumnSidecar at accepted
    rw [ValidationResult.andThenM_eq_ok_accept] at accepted
    have counts := partialCountsOutcome_eq_accept.mp accepted.1
    have lt := (Array.getElem?_eq_some_iff.mp pos).choose
    rw [PartialDataColumnSidecar.blobIndices_size] at lt
    have hc : k < part.sidecar.partialColumn.data.size := counts.2.1.symm ▸ lt
    have hp : k < part.sidecar.kzgProofs.data.size := counts.2.2.symm ▸ lt
    exact ⟨(i, _, _), mem_columnEntries_iff.mpr
      ⟨part, member, same, k, pos, Array.getElem?_eq_getElem hc, Array.getElem?_eq_getElem hp⟩,
      by simp⟩

/-- A nonempty bid gives a column exactly when matching messages cover every position. -/
theorem assembleGloasDataColumnSidecar_isSome_iff
    (known : store.blocks[group.beaconBlockRoot]? = some block) :
    (assembleGloasDataColumnSidecar group index parts).isSome ↔
      (block.bidCommitments gloas).data.size ≠ 0 ∧
        ∀ i < (block.bidCommitments gloas).data.size,
          ∃ part ∈ parts, part.Matches group index ∧
            part.sidecar.cellsPresentBitmap.bits[i]? = some true := by
  unfold assembleGloasDataColumnSidecar
  by_cases empty : (block.bidCommitments gloas).data.size = 0
  · simp only [known, guard, empty, ne_eq, not_true_eq_false, ite_false, bind, Option.bind,
      failure, Alternative.failure, Option.isSome_none, Bool.false_eq_true, false_and]
  -- There is one lookup for each position, even when more than one message covers it.
  simp only [known, guard, empty, ne_eq, not_false_eq_true, ite_true, bind, Option.bind, true_and]
  have cover := isSome_mapM_iff (g := fun i => (columnEntries group index parts).lookup i)
    (xs := List.range (block.bidCommitments gloas).data.size)
  simp only [List.mem_range, lookup_columnEntries_isSome_iff] at cover
  rw [← cover]
  cases found : (List.range (block.bidCommitments gloas).data.size).mapM
      (fun i => (columnEntries group index parts).lookup i) with
  | none => rfl
  | some pairs =>
    have len := mapM_some_length found
    rw [List.length_range] at len
    simp [len]

/-- Every pair in the assembled column comes from the corresponding blob of a matching part. -/
theorem assembleGloasDataColumnSidecar_provenance
    -- The inputs give a full sidecar.
    (built : assembleGloasDataColumnSidecar group index parts = some sidecar) :
    -- The sidecar names the requested block.
    sidecar.beaconBlockRoot gloas = group.beaconBlockRoot ∧
      -- It has the requested slot.
      sidecar.slot gloas = group.slot gloas ∧
      -- It has the requested column.
      sidecar.index = index ∧
      -- The block is in the store.
      ∃ block, store.blocks[group.beaconBlockRoot]? = some block ∧
        -- There is one cell per bid commitment.
        sidecar.column.data.size = (block.bidCommitments gloas).data.size ∧
        -- There is one proof per bid commitment.
        sidecar.kzgProofs.data.size = (block.bidCommitments gloas).data.size ∧
        -- At each position in the bid, a matching input supplies the pair.
        ∀ i < (block.bidCommitments gloas).data.size,
          ∃ part ∈ parts, part.Matches group index ∧
            -- The packed offset k of that input names position i.
            ∃ k : Nat, part.sidecar.blobIndices[k]? = some i ∧
              -- The cell is the one at k.
              sidecar.column.data[i]? = part.sidecar.partialColumn.data[k]? ∧
              -- The proof is the one at k.
              sidecar.kzgProofs.data[i]? = part.sidecar.kzgProofs.data[k]? := by
  cases known : store.blocks[group.beaconBlockRoot]? with
  | none => simp [assembleGloasDataColumnSidecar, known] at built
  | some block =>
    have nonempty := (assembleGloasDataColumnSidecar_isSome_iff known).mp
      (Option.isSome_iff_exists.mpr ⟨_, built⟩) |>.1
    simp only [assembleGloasDataColumnSidecar, known, guard, ite_eq_left nonempty, bind,
      Option.bind] at built
    cases mapped : (List.range (block.bidCommitments gloas).data.size).mapM
        (fun i => (columnEntries group index parts).lookup i) with
    | none => simp [mapped] at built
    | some pairs =>
      have len := mapM_some_length mapped
      rw [List.length_range] at len
      simp only [mapped, len, dite_true, pure, Option.some.injEq] at built
      subst sidecar
      refine ⟨rfl, rfl, rfl, block, rfl, by simp [len], by simp [len], ?_⟩
      intro i hi
      -- The i-th result is the lookup for i, even if earlier positions had duplicates.
      have read := mapM_some_getElem? mapped i
      have atPair := List.getElem?_eq_getElem (l := pairs) (i := i) (by rwa [len])
      obtain ⟨cell, proof, atPair⟩ : ∃ c p, pairs[i]? = some (c, p) := ⟨_, _, atPair⟩
      rw [List.getElem?_range hi, atPair, Option.bind_some] at read
      obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp read.symm
      have mem : (i, cell, proof) ∈ columnEntries group index parts := by simp [eq]
      obtain ⟨part, member, same, k, pos, hc, hp⟩ := mem_columnEntries_iff.mp mem
      refine ⟨part, member, same, k, pos, ?_, ?_⟩ <;>
        simp only [List.getElem?_toArray, List.getElem?_map, atPair, Option.map_some, hc, hp]

variable {config : Config} {subscribed : List SubnetID} {seen seen' : Seen}
  {currentTimeMs subnetId : UInt64} {outcome : Option ValidationResult}
  {published : List (SubnetID × DataColumnSidecar preset fork)}

/-- A missing pair leaves the seen keys unchanged and gives nothing to publish. -/
theorem importGloasColumnParts_of_none
    (missing : assembleGloasDataColumnSidecar group index parts = none) :
    importGloasColumnParts config subscribed seen group index parts currentTimeMs subnetId =
      .ok (none, [], seen) := by
  simp [importGloasColumnParts, missing, pure, Except.pure]

/-- Full acceptance records the key and publishes exactly on a subscribed subnet. -/
theorem importGloasColumnParts_of_checked {result : ValidationResult}
    -- The inputs give a full sidecar.
    (built : assembleGloasDataColumnSidecar group index parts = some sidecar)
    -- The full gossip check gives a verdict.
    (checked : validateGloasDataColumnSidecar config setup seen store gloas sidecar
      currentTimeMs subnetId = .ok result) :
    -- The import returns that verdict.
    importGloasColumnParts config subscribed seen group index parts currentTimeMs subnetId =
      .ok (some result,
        -- It sends the sidecar only on acceptance and subscription.
        if result = .accept ∧ subnetId ∈ subscribed then [(subnetId, sidecar)] else [],
        -- The seen keys depend on acceptance alone.
        if result = .accept then seen.recordColumnSidecar sidecar else seen) := by
  simp only [importGloasColumnParts, built, checked, bind, Except.bind]
  by_cases valid : result = .accept
  · subst result
    -- The full check has already established freshness and the exact subnet of the column.
    unfold validateGloasDataColumnSidecar at checked
    rw [ValidationResult.andThenM_eq_ok_accept, ignoreUnless_eq_accept, bind_ok_iff] at checked
    obtain ⟨fresh, subnet, computed, rest⟩ := checked
    rw [ValidationResult.andThenM_eq_ok_accept, rejectUnless_eq_accept] at rest
    have unseen : seen.containsDataColumnSidecar sidecar = false := by
      simpa [Seen.containsDataColumnSidecar, gloas] using fresh
    have sub := mapError_ok_iff.mp computed
    rw [beq_iff_eq.mp rest.1] at sub
    simp [importBuiltDataColumnSidecars, unseen, sub, Except.mapError, bind, Except.bind,
      pure, Except.pure]
  · simp [valid, pure, Except.pure]

/-- Every publication comes from assembly and passes full gossip validation. -/
theorem assembleGloasDataColumnSidecar_of_published
    -- The import returns a list of publications.
    (ran : importGloasColumnParts config subscribed seen group index parts currentTimeMs subnetId =
      .ok (outcome, published, seen'))
    -- The sidecar is in that list.
    {subnet : SubnetID} (sent : (subnet, sidecar) ∈ published) :
    -- It is the sidecar assembled from the input messages.
    assembleGloasDataColumnSidecar group index parts = some sidecar ∧
      -- The full check accepts it, including the batch of all its proofs.
      validateGloasDataColumnSidecar config setup seen store gloas sidecar currentTimeMs subnetId =
        .ok .accept ∧
      -- The node subscribes to the subnet.
      subnet ∈ subscribed := by
  cases built : assembleGloasDataColumnSidecar group index parts with
  | none =>
    rw [importGloasColumnParts_of_none built] at ran
    cases ran
    cases sent
  | some full =>
    cases checked : validateGloasDataColumnSidecar config setup seen store gloas full
        currentTimeMs subnetId with
    | error e => simp [importGloasColumnParts, built, checked, bind, Except.bind] at ran
    | ok result =>
      rw [importGloasColumnParts_of_checked built checked] at ran
      cases ran
      split at sent
      · rename_i yes
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp sent)
        exact ⟨rfl, yes.1 ▸ checked, yes.2⟩
      · cases sent

end EthLib.Consensus
