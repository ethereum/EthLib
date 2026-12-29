module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Gossip.ColumnAssembly
public import EthLib.Consensus.Proofs.DataAvailability.Column
public import EthLib.Consensus.Proofs.Gossip.CrossSeed

/-!
# Coverage and provenance of a Gloas column assembled from partial messages

For a known block, a column exists exactly when the bid is nonempty and messages cover it.

Each position gets its cell and proof from the same offset of one matching message.

Only full acceptance records the key or publishes the column.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Kzg Networking.Gossip
open DataAvailability (ColumnIndex)

variable {preset : Preset} {fork : Fork} {store : Store preset fork}
  {gloas : .glamsterdam ≤ fork} {group : PartialDataColumnGroupID fork} {index : ColumnIndex}
  {messages : List (PartialColumnMessage preset fork)} {block : BeaconBlock preset fork}
  {sidecar : DataColumnSidecar preset fork} {i : Nat}

/-- Each entry reads all three lists of one matching message at the same offset. -/
theorem mem_partialColumnEntries_iff {cell : Cell} {proof : KZGProof} :
    -- Position i carries this pair.
    (i, cell, proof) ∈ partialColumnEntries gloas group index messages ↔
      -- A message in the input has the requested key.
      ∃ message ∈ messages, message.Matches gloas group index ∧
        -- Offset k names blob i.
        ∃ k : Nat, message.sidecar.blobIndices[k]? = some i ∧
          -- The cell is at k.
          message.sidecar.partialColumn.data[k]? = some cell ∧
          -- Its proof is at k too.
          message.sidecar.kzgProofs.data[k]? = some proof := by
  simp only [partialColumnEntries, List.mem_flatMap]
  refine exists_congr fun message => and_congr_right fun _ => ?_
  by_cases same : message.Matches gloas group index
  · simp only [same, ite_true, true_and, List.mem_iff_getElem?, List.getElem?_zip_eq_some,
      Array.getElem?_toList]
  · simp [same]

/-- With passing counts, a pair is found exactly when a matching message sets its bit. -/
private theorem lookup_partialColumnEntries_isSome_iff
    (counts : ∀ message ∈ messages, message.Matches gloas group index →
      partialCountsOutcome message.sidecar = .accept) :
    ((partialColumnEntries gloas group index messages).lookup i).isSome ↔
      ∃ message ∈ messages, message.Matches gloas group index ∧
        message.sidecar.cellsPresentBitmap.bits[i]? = some true := by
  rw [List.lookup_isSome_iff]
  constructor
  · rintro ⟨⟨j, cell, proof⟩, mem, eq⟩
    change (i == j) = true at eq
    obtain ⟨message, member, same, k, pos, _⟩ := mem_partialColumnEntries_iff.mp mem
    refine ⟨message, member, same, PartialDataColumnSidecar.mem_blobIndices_iff.mp ?_⟩
    exact Array.mem_iff_getElem?.mpr ⟨k, by rwa [beq_iff_eq.mp eq]⟩
  · rintro ⟨message, member, same, bit⟩
    obtain ⟨k, pos⟩ := Array.mem_iff_getElem?.mp
      (PartialDataColumnSidecar.mem_blobIndices_iff.mpr bit)
    -- The counts give both lengths, so neither zip loses this bit.
    have passed := partialCountsOutcome_eq_accept.mp (counts message member same)
    have lt := (Array.getElem?_eq_some_iff.mp pos).choose
    rw [PartialDataColumnSidecar.blobIndices_size] at lt
    have hc : k < message.sidecar.partialColumn.data.size := passed.2.1.symm ▸ lt
    have hp : k < message.sidecar.kzgProofs.data.size := passed.2.2.symm ▸ lt
    exact ⟨(i, _, _), mem_partialColumnEntries_iff.mpr
      ⟨message, member, same, k, pos, Array.getElem?_eq_getElem hc,
        Array.getElem?_eq_getElem hp⟩, by simp⟩

/-- For a known block, a column exists exactly when the bid is nonempty and messages cover it. -/
theorem assembleGloasDataColumnSidecar_isSome_iff
    -- The store holds the block of the group.
    (known : store.blocks[group.beaconBlockRoot]? = some block)
    -- Every matching message passes the count checks of partial gossip.
    (counts : ∀ message ∈ messages, message.Matches gloas group index →
      partialCountsOutcome message.sidecar = .accept) :
    -- The messages give a full sidecar.
    (assembleGloasDataColumnSidecar store gloas group index messages).isSome ↔
      -- The bid is nonempty.
      (block.bidCommitments gloas).data.size ≠ 0 ∧
        -- Each bid position has its bit set in some matching message.
        ∀ i < (block.bidCommitments gloas).data.size,
          ∃ message ∈ messages, message.Matches gloas group index ∧
            message.sidecar.cellsPresentBitmap.bits[i]? = some true := by
  unfold assembleGloasDataColumnSidecar
  by_cases empty : (block.bidCommitments gloas).data.size = 0
  · simp [known, Array.eq_empty_of_size_eq_zero empty]
  -- There is one lookup for each position, even when more than one message covers it.
  simp only [known, Option.bind_eq_bind, Option.bind_some, empty, ne_eq, not_false_eq_true,
    guard_true, true_and]
  have cover := isSome_mapM_iff
    (g := fun i => (partialColumnEntries gloas group index messages).lookup i)
    (xs := List.range (block.bidCommitments gloas).data.size)
  simp only [List.mem_range, lookup_partialColumnEntries_isSome_iff counts] at cover
  rw [← cover]
  cases found : (List.range (block.bidCommitments gloas).data.size).mapM
      (fun i => (partialColumnEntries gloas group index messages).lookup i) with
  | none => simp
  | some pairs =>
    have len := mapM_some_length found
    rw [List.length_range] at len
    simp [len]

/-- Every pair in the assembled column comes from the same offset of one matching message. -/
theorem assembleGloasDataColumnSidecar_provenance
    -- The inputs give a full sidecar.
    (built : assembleGloasDataColumnSidecar store gloas group index messages = some sidecar) :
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
        -- At each position in the bid, a matching message supplies the pair.
        ∀ i < (block.bidCommitments gloas).data.size,
          ∃ message ∈ messages, message.Matches gloas group index ∧
            -- The packed offset k of that message names position i.
            ∃ k : Nat, message.sidecar.blobIndices[k]? = some i ∧
              -- The cell is the one at k.
              sidecar.column.data[i]? = message.sidecar.partialColumn.data[k]? ∧
              -- The proof is the one at k.
              sidecar.kzgProofs.data[i]? = message.sidecar.kzgProofs.data[k]? := by
  cases known : store.blocks[group.beaconBlockRoot]? with
  | none => simp [assembleGloasDataColumnSidecar, known] at built
  | some block =>
    by_cases empty : (block.bidCommitments gloas).data.size = 0
    · simp [assembleGloasDataColumnSidecar, known, Array.eq_empty_of_size_eq_zero empty] at built
    simp only [assembleGloasDataColumnSidecar, known, Option.bind_eq_bind, Option.bind_some, empty,
      ne_eq, not_false_eq_true, guard_true] at built
    cases mapped : (List.range (block.bidCommitments gloas).data.size).mapM
        (fun i => (partialColumnEntries gloas group index messages).lookup i) with
    | none => simp [mapped] at built
    | some pairs =>
      have len := mapM_some_length mapped
      rw [List.length_range] at len
      simp only [mapped, len, Option.pure_def, Option.bind_some, dite_true,
        Option.some.injEq] at built
      subst sidecar
      refine ⟨rfl, rfl, rfl, block, rfl, by simp [len], by simp [len], ?_⟩
      intro i hi
      -- The i-th result is the lookup for i, even if earlier positions had duplicates.
      have read := mapM_some_getElem? mapped i
      have atPair := List.getElem?_eq_getElem (l := pairs) (i := i) (by rwa [len])
      obtain ⟨cell, proof, atPair⟩ : ∃ c p, pairs[i]? = some (c, p) := ⟨_, _, atPair⟩
      rw [List.getElem?_range hi, atPair, Option.bind_some] at read
      obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp read.symm
      have mem : (i, cell, proof) ∈ partialColumnEntries gloas group index messages := by
        simp [eq]
      obtain ⟨message, member, same, k, pos, hc, hp⟩ := mem_partialColumnEntries_iff.mp mem
      refine ⟨message, member, same, k, pos, ?_, ?_⟩ <;>
        simp only [List.getElem?_toArray, List.getElem?_map, atPair, Option.map_some, hc, hp]

variable {config : Config} {setup : TrustedSetup} {subscribed : List SubnetID} {seen seen' : Seen}
  {currentTimeMs subnetId : UInt64} {outcome : Option ValidationResult}
  {published : List (SubnetID × DataColumnSidecar preset fork)}

/-- With no full column, the import leaves the seen keys unchanged and publishes nothing. -/
theorem importGloasColumnParts_of_assemble_eq_none
    (missing : assembleGloasDataColumnSidecar store gloas group index messages = none) :
    importGloasColumnParts config setup store gloas subscribed seen group index messages
      currentTimeMs subnetId = .ok (none, [], seen) := by
  simp [importGloasColumnParts, missing, pure, Except.pure]

/-- With a full column, the import returns the verdict of the full check.

Only acceptance records the key, and then the node publishes exactly when it subscribes. -/
theorem importGloasColumnParts_of_checked {result : ValidationResult}
    -- The inputs give a full sidecar.
    (built : assembleGloasDataColumnSidecar store gloas group index messages = some sidecar)
    -- The full gossip check gives a verdict.
    (checked : validateGloasDataColumnSidecar config setup seen store gloas sidecar
      currentTimeMs subnetId = .ok result) :
    -- The import returns that verdict.
    importGloasColumnParts config setup store gloas subscribed seen group index messages
        currentTimeMs subnetId =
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

/-- Every publication is the assembled column, accepted by the full check, on its subnet. -/
theorem importGloasColumnParts_of_mem_published
    -- The import returns a list of publications.
    (ran : importGloasColumnParts config setup store gloas subscribed seen group index messages
      currentTimeMs subnetId = .ok (outcome, published, seen'))
    -- The sidecar is in that list.
    {subnet : SubnetID} (sent : (subnet, sidecar) ∈ published) :
    -- It is the sidecar assembled from the input messages.
    assembleGloasDataColumnSidecar store gloas group index messages = some sidecar ∧
      -- The full check accepts it, including the batch of all its proofs.
      validateGloasDataColumnSidecar config setup seen store gloas sidecar currentTimeMs subnetId =
        .ok .accept ∧
      -- It goes out on the subnet that the full check accepted.
      subnet = subnetId ∧
      -- The node subscribes to that subnet.
      subnetId ∈ subscribed := by
  cases built : assembleGloasDataColumnSidecar store gloas group index messages with
  | none =>
    rw [importGloasColumnParts_of_assemble_eq_none built] at ran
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
        exact ⟨rfl, yes.1 ▸ checked, rfl, yes.2⟩
      · cases sent

end EthLib.Consensus
