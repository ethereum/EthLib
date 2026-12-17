module

public import EthLib.Execution.History.HeaderProof
public import EthLib.Consensus.Proofs.LightClient.Containers

/-!
# Proofs: the nodes of a beacon block that the header proofs of history files open

A header proof climbs from the block hash to the root of a beacon block.

The history files fix the node where it starts by a number, for each range of forks.

Each number is the node of the beacon block containers at that path, at every preset.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Consensus
open EthLib.Serialization.Ssz
open EthLib.Execution.History

variable {preset : Preset} {fork : Base.Fork}

/-- A path in the body of a beacon block continues below node 12, where the body sits. -/
private theorem getGeneralizedIndex_block_body {rest : List PathStep} {inner whole : Nat}
    (suffix : getGeneralizedIndex (SszType.desc (BeaconBlockBody preset fork)) rest = .ok inner)
    (joined : gindexConcat 12 inner = .ok whole) :
    getGeneralizedIndex (SszType.desc (BeaconBlock preset fork)) (.field "body" :: rest) =
      .ok whole := by
  have desc : SszType.desc (BeaconBlock preset fork) =
      .container ["slot", "proposer_index", "parent_root", "state_root", "body"]
        [SszType.desc Slot, SszType.desc ValidatorIndex, SszType.desc Root, SszType.desc Root,
          SszType.desc (BeaconBlockBody preset fork)] := rfl
  -- The body is field 4 of 5, so the tree has 8 leaves and the body is node 12.
  have named : (SszType.desc (BeaconBlock preset fork)).resolveStep (.field "body") =
      .ok (12, some (SszType.desc (BeaconBlockBody preset fork))) := by
    rw [desc]
    simpa [nextPow2, depthFor] using resolveStep_container
      ["slot", "proposer_index", "parent_root", "state_root", "body"]
      [SszType.desc Slot, SszType.desc ValidatorIndex, SszType.desc Root, SszType.desc Root,
        SszType.desc (BeaconBlockBody preset fork)] "body" 4 _ rfl rfl
  exact getGeneralizedIndex_step named suffix joined

/-- At Paris, the block hash of the payload of a body is node 412. -/
private theorem executionBlockHashGindex_paris :
    getGeneralizedIndex (SszType.desc (BeaconBlockBody preset .paris))
      [.field "execution_payload", .field "block_hash"] = .ok EXECUTION_BLOCK_HASH_GINDEX := by
  -- The body has 10 fields and the payload 14, so each has 16 leaves.
  obtain ⟨fields, desc, counted, chosen⟩ : ∃ fields,
      SszType.desc (BeaconBlockBody preset .paris) =
        .container (BeaconBlockBody.names .paris) fields ∧ fields.length = 10 ∧
      fields[9]? = some (SszType.desc (ExecutionPayload preset .paris)) :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨payloadFields, payloadDesc, payloadCounted, hashChosen⟩ : ∃ fields,
      SszType.desc (ExecutionPayload preset .paris) =
        .container (ExecutionPayload.names .paris) fields ∧ fields.length = 14 ∧
      fields[12]? = some (SszType.desc Base.Hash32) :=
    ⟨_, rfl, rfl, rfl⟩
  have filled : nextPow2 fields.length = 16 := by rw [counted]; simp [nextPow2, depthFor]
  have payloadFilled : nextPow2 payloadFields.length = 16 := by
    rw [payloadCounted]; simp [nextPow2, depthFor]
  rw [desc]
  rw [payloadDesc] at chosen
  exact getGeneralizedIndex_step
    (filled ▸ resolveStep_container _ _ _ _ _ (by decide) chosen)
    (getGeneralizedIndex_step
      (payloadFilled ▸ resolveStep_container _ _ _ _ _ (by decide) hashChosen)
      (getGeneralizedIndex_nil _) (gindexConcat_root_right (by decide)))
    (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

/-- From the Merge until Deneb, the block hash of the payload is node 3228 of a beacon block. -/
theorem executionProofGindex_eq (merged : .paris ≤ fork) (beforeDeneb : fork < .dencun) :
    getGeneralizedIndex (SszType.desc (BeaconBlock preset fork))
      [.field "body", .field "execution_payload", .field "block_hash"] =
      .ok EXECUTION_PROOF_GINDEX := by
  -- Paris is the body-relative node 412 proved directly, and Capella is the shared lemma.
  have inner : getGeneralizedIndex (SszType.desc (BeaconBlockBody preset fork))
      [.field "execution_payload", .field "block_hash"] = .ok EXECUTION_BLOCK_HASH_GINDEX := by
    by_cases paris : fork = .paris
    · subst paris; exact executionBlockHashGindex_paris
    · have capella : .shapella ≤ fork := by
        cases fork <;> first | exact absurd rfl paris | exact absurd merged (by decide) | decide
      have beforeGloas : fork < .glamsterdam := by
        cases fork <;> first | exact absurd beforeDeneb (by decide) | decide
      have notDeneb : ¬ .dencun ≤ fork := by
        cases fork <;> first | exact absurd beforeDeneb (by decide) | decide
      simpa [notDeneb] using
        executionBlockHashGindex_eq_of_lt (preset := preset) capella beforeGloas
  exact getGeneralizedIndex_block_body inner
    (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

/-- From Deneb until Gloas, the block hash of the payload is node 6444 of a beacon block. -/
theorem executionProofGindexDeneb_eq (deneb : .dencun ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    getGeneralizedIndex (SszType.desc (BeaconBlock preset fork))
      [.field "body", .field "execution_payload", .field "block_hash"] =
      .ok EXECUTION_PROOF_GINDEX_DENEB := by
  -- The block hash is node 812 of the body, and the body is node 12 of the block.
  have capella : .shapella ≤ fork := by
    cases fork <;> first | exact absurd deneb (by decide) | decide
  have inner := executionBlockHashGindex_eq_of_lt (preset := preset) capella beforeGloas
  simp only [deneb, ↓reduceIte] at inner
  exact getGeneralizedIndex_block_body inner
    (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

/-- From Gloas, the parent block hash of the bid is node 25384 of a beacon block. -/
theorem executionProofGindexGloas_eq (gloas : .glamsterdam ≤ fork) :
    getGeneralizedIndex (SszType.desc (BeaconBlock preset fork))
      [.field "body", .field "signed_execution_payload_bid", .field "message",
        .field "parent_block_hash"] =
      .ok EXECUTION_PROOF_GINDEX_GLOAS := by
  -- The parent block hash is node 2856 of the body, and the body is node 12 of the block.
  exact getGeneralizedIndex_block_body (executionBlockHashGindexGloas_eq_of_le gloas)
    (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

end EthLib.Engine
