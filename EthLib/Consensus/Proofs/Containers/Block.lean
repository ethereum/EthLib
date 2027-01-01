module

public import EthLib.Consensus.Containers.Block
public import EthLib.Consensus.Proofs.Containers.Attestation
public import EthLib.Consensus.Proofs.Containers.Bid
public import EthLib.Consensus.Proofs.Containers.Builder
public import EthLib.Consensus.Proofs.Containers.Execution
public import EthLib.Consensus.Proofs.Containers.Requests
public import EthLib.Consensus.Proofs.Containers.SyncCommittee
public import EthLib.Serialization.Proofs.Ssz.Type.CompatibilityIndices
public import EthLib.Serialization.Proofs.Ssz.Type.PathSteps
public import EthLib.Serialization.Ssz.Typed.Gindex

/-!
# Proofs: the beacon block is lawful at every fork

The body has distinct field names at every fork, and converts to and from its fields.

So the body, the block and the signed block decode back from their bytes, at every fork.

At Fulu the body has the thirteen fields of Electra, and at Gloas the thirteen fields of Gloas.

At Heze the body has eleven of the thirteen places of Gloas, and two gaps.

The vectors whose length comes from the preset need that length to be positive.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- The genesis block holds the state root, and zero in its slot, proposer and parent root.

Its body is the one that the default value of the body type stands for. -/
theorem BeaconBlock.genesis_fields {stateRoot : Root} {block : BeaconBlock preset fork}
    (built : BeaconBlock.genesis preset fork stateRoot = .ok block) :
    block.slot = 0 ∧ block.proposerIndex = 0 ∧ block.parentRoot = Vector.replicate 32 0 ∧
      block.stateRoot = stateRoot ∧
      ∃ value, (SszType.desc (BeaconBlockBody preset fork)).default = .ok value ∧
        SszType.ofValue value = .ok block.body := by
  unfold BeaconBlock.genesis at built
  simp only [bind_ok_iff] at built
  obtain ⟨value, isDefault, body, decoded, built⟩ := built
  cases built
  exact ⟨rfl, rfl, rfl, rfl, value, isDefault, decoded⟩

/-- The field names of a body are distinct at every fork. -/
theorem BeaconBlockBody.names_nodup : (BeaconBlockBody.names fork).Nodup := by
  have all : (["randao_reveal", "eth1_data", "graffiti", "proposer_slashings",
      "attester_slashings", "attestations", "deposits", "voluntary_exits", "sync_aggregate",
      "execution_payload", "bls_to_execution_changes", "blob_kzg_commitments",
      "execution_requests", "signed_execution_payload_bid", "payload_attestations",
      "parent_execution_requests"] : List String).Nodup := by decide
  refine all.sublist ?_
  unfold BeaconBlockBody.names
  exact ((((((((((List.Sublist.refl _).append (untilNames_sublist _)).append
    (List.Sublist.refl _)).append (untilNames_sublist _)).append (List.Sublist.refl _)).append
    (sinceNames_sublist _)).append (duringNames_sublist _)).append (sinceNames_sublist _)).append
    (duringNames_sublist _)).append (duringNames_sublist _)).append (sinceNames_sublist _)

/-- At Fulu, the fields of a body are those of Electra, in their order. -/
theorem BeaconBlockBody.names_fusaka :
    BeaconBlockBody.names .fusaka =
      ["randao_reveal", "eth1_data", "graffiti", "proposer_slashings", "attester_slashings",
        "attestations", "deposits", "voluntary_exits", "sync_aggregate", "execution_payload",
        "bls_to_execution_changes", "blob_kzg_commitments", "execution_requests"] := by
  decide

/-- At Gloas, the payload, its commitments and its requests give way to the bid and two lists. -/
theorem BeaconBlockBody.names_glamsterdam :
    BeaconBlockBody.names .glamsterdam =
      ["randao_reveal", "eth1_data", "graffiti", "proposer_slashings", "attester_slashings",
        "attestations", "deposits", "voluntary_exits", "sync_aggregate",
        "bls_to_execution_changes", "signed_execution_payload_bid", "payload_attestations",
        "parent_execution_requests"] := by
  decide

/-- At Heze, the vote on the deposit contract and the deposits leave the body. -/
theorem BeaconBlockBody.names_heze :
    BeaconBlockBody.names .heze =
      ["randao_reveal", "graffiti", "proposer_slashings", "attester_slashings", "attestations",
        "voluntary_exits", "sync_aggregate", "bls_to_execution_changes",
        "signed_execution_payload_bid", "payload_attestations", "parent_execution_requests"] := by
  decide

/-- Every field of a body at Heze sits at the place it has at Gloas.

So a proof of one of these fields against a Gloas body root keeps its path at Heze. -/
theorem BeaconBlockBody.fieldPlace_heze :
    ∀ name ∈ BeaconBlockBody.names .heze,
      fieldPlace (BeaconBlockBody.activeFields .heze) (BeaconBlockBody.names .heze) name =
        fieldPlace (BeaconBlockBody.activeFields .glamsterdam)
          (BeaconBlockBody.names .glamsterdam) name := by
  decide

/-- At Gloas, the vote on the deposit contract and the deposits sit at places 1 and 6.

Those places are the gaps of the Heze layout. -/
theorem BeaconBlockBody.fieldPlace_removed_heze :
    -- At Gloas the removed fields sit at these places.
    fieldPlace (BeaconBlockBody.activeFields .glamsterdam) (BeaconBlockBody.names .glamsterdam)
        "eth1_data" = some 1 ∧
      fieldPlace (BeaconBlockBody.activeFields .glamsterdam)
        (BeaconBlockBody.names .glamsterdam) "deposits" = some 6 ∧
      -- At Heze those places are gaps.
      (BeaconBlockBody.activeFields .heze)[1]? = some false ∧
      (BeaconBlockBody.activeFields .heze)[6]? = some false := by
  decide

/-- Every field of a body at Heze has the generalized index it has at Gloas, at every preset. -/
theorem BeaconBlockBody.getGeneralizedIndex_heze {name : String}
    (kept : name ∈ BeaconBlockBody.names .heze) :
    SszType.getGeneralizedIndex (BeaconBlockBody preset .heze) [.field name] =
      SszType.getGeneralizedIndex (BeaconBlockBody preset .glamsterdam) [.field name] := by
  have placed : ∀ name ∈ BeaconBlockBody.names .heze,
      (fieldPlace (BeaconBlockBody.activeFields .heze) (BeaconBlockBody.names .heze)
        name).isSome := by
    decide
  obtain ⟨place, found⟩ := Option.isSome_iff_exists.mp (placed name kept)
  unfold SszType.getGeneralizedIndex
  refine getGeneralizedIndex_eq_of_fieldPlace (leftActive := BeaconBlockBody.activeFields .heze)
    (rightActive := BeaconBlockBody.activeFields .glamsterdam) ?_ ?_ found
    ((BeaconBlockBody.fieldPlace_heze name kept) ▸ found) <;> rfl

open SszType in
/-- A block has the root of its header, whose last field is the root of the body of the block.

This holds with no assumption on the preset. -/
theorem BeaconBlock.hashTreeRoot_header {block : BeaconBlock preset fork} {bodyRoot : Root}
    (rooted : hashTreeRoot block.body = .ok bodyRoot) :
    hashTreeRoot (BeaconBlockHeader.mk block.slot block.proposerIndex block.parentRoot
      block.stateRoot bodyRoot) = hashTreeRoot block := by
  -- The body and its root have the same untyped root.
  have bodyOk : SszType.root block.body = .ok ⟨bodyRoot.toArray⟩ := by
    revert rooted
    unfold SszType.hashTreeRoot
    cases SszType.root block.body with
    | error fault => simp [bind, Except.bind]
    | ok bytes =>
      simp only [bind, Except.bind]
      intro chunked
      rw [toChunk_ok_iff.mp chunked]
  have rootOk : SszType.root bodyRoot = .ok ⟨bodyRoot.toArray⟩ := by
    rw [LawfulSszType.root_eq]
    exact SszType.hashTreeRoot_ok_iff.mp (SszType.hashTreeRoot_bytes32 bodyRoot)
  -- Both containers summarize the same five roots.
  have headerEq : SszType.root (BeaconBlockHeader.mk block.slot block.proposerIndex
      block.parentRoot block.stateRoot bodyRoot) =
      SszFields.roots (block.slot, block.proposerIndex, block.parentRoot, block.stateRoot,
        bodyRoot) >>= summaryRoot (.container ["slot", "proposer_index", "parent_root",
          "state_root", "body_root"]) := rfl
  have blockEq : SszType.root block =
      SszFields.roots (block.slot, block.proposerIndex, block.parentRoot, block.stateRoot,
        block.body) >>= summaryRoot (.container ["slot", "proposer_index", "parent_root",
          "state_root", "body"]) := rfl
  unfold SszType.hashTreeRoot
  rw [headerEq, blockEq]
  -- The names of the fields do not change the root.
  have names : summaryRoot (.container ["slot", "proposer_index", "parent_root", "state_root",
      "body_root"]) = summaryRoot (.container ["slot", "proposer_index", "parent_root",
        "state_root", "body"]) := by
    funext roots
    exact hashTreeRoot_container_names _ _ _ _
  rw [names]
  simp only [SszFields.roots, bodyOk, rootOk]

/-- Before Gloas, a block body is sized, since the preset bounds every count in it. -/
theorem BeaconBlockBody.sized_of_lt [LawfulSszType (BeaconBlockBody preset fork)]
    (before : fork < .glamsterdam) (body : BeaconBlockBody preset fork) :
    SszType.Sized body := by
  apply SszType.sized_of_countsBounded
  have bound : ∀ x : UInt64, x.toNat < 2 ^ 256 :=
    fun x => Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (by decide)
  have gloas : ¬Fork.glamsterdam ≤ fork := not_switch_of_lt before
  have heze : ¬Fork.heze ≤ fork := fun later => gloas (Nat.le_trans (by decide) later)
  have beforeHeze : fork < .heze := Nat.lt_of_not_le heze
  have product : ∀ x y : UInt64, x.toNat * y.toNat < 2 ^ 256 := fun x y =>
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (UInt64.toNat_lt x) (UInt64.toNat_lt y))
      (by decide)
  -- The lists of the fork and their limits.
  have forkList : ∀ {α : Type} [SszType α] {n : Nat} {p : Option Nat},
      (SszType.desc (ForkList .glamsterdam fork α n p)).countsBounded
        = (decide (n < 2 ^ 256) && (SszType.desc α).countsBounded) := by
    intro α _ n p
    rw [desc_forkList before]
    rfl
  have forkBitlist : ∀ {n : Nat} {p : Option Nat},
      (SszType.desc (ForkBitlist .glamsterdam fork n p)).countsBounded = decide (n < 2 ^ 256) := by
    intro n p
    rw [desc_forkBitlist before]
    rfl
  have attesters : maxAttesters preset fork < 2 ^ 256 := by
    unfold maxAttesters
    split
    · exact product _ _
    · exact bound _
  -- The nested containers whose limits the preset sets.
  have attestation : (SszType.desc (Attestation preset fork)).countsBounded = true := by
    unfold SszType.desc Attestation.instSszType SszType.forkContainer
    by_cases electra : Fork.pectra ≤ fork <;>
      simp [gloas, electra, SszType.container, SszFields.descs, Desc.countsBounded,
        Desc.allCountsBounded, forkBitlist, attesters] <;> decide
  have indexed : (SszType.desc (IndexedAttestation preset fork)).countsBounded = true := by
    unfold SszType.desc instSszTypeIndexedAttestation SszType.forkContainer
    simp [gloas, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, forkList, attesters]
    decide
  have requests : (SszType.desc (ExecutionRequests preset fork)).countsBounded = true := by
    unfold SszType.desc ExecutionRequests.instSszType SszType.forkContainer
    simp [gloas, heze, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, forkList, bound]
    decide
  have payload := ExecutionPayload.countsBounded_of_lt (preset := preset) before
  unfold SszType.desc BeaconBlockBody.instSszType SszType.forkContainer
  by_cases altair : Fork.altair ≤ fork <;> by_cases bellatrix : Fork.bellatrix ≤ fork <;>
    by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
    by_cases electra : Fork.pectra ≤ fork <;>
    simp [SszType.desc, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, altair, bellatrix, capella, deneb, electra, gloas, before, beforeHeze,
      bound, attestation, indexed, requests, payload, Desc.uint64]

/-- The body of a sized block is sized. -/
theorem BeaconBlock.sized_body {block : BeaconBlock preset fork} (sized : SszType.Sized block) :
    SszType.Sized block.body := by
  cases sized with
  | container each =>
    exact each (SszType.desc (BeaconBlockBody preset fork), SszType.toValue block.body)
      (by simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues])

/-- A block whose body is sized is sized, since its other fields are fixed. -/
theorem BeaconBlock.sized_of_body {block : BeaconBlock preset fork}
    (sized : SszType.Sized block.body) : SszType.Sized block := by
  refine .container fun pair member => ?_
  simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues] at member
  repeat' rcases member with rfl | member
  all_goals first | exact .byteVector _ _ | exact .uint _ _ | exact sized

/-- A path in the body of a beacon block continues below node 12, where the body sits.

The Phase 0 beacon chain specification makes the body the last of five fields, §BeaconBlock. -/
theorem BeaconBlock.getGeneralizedIndex_body {rest : List PathStep} {inner whole : Nat}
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
    simpa [nextPow2, depthFor, Nat.ceilDiv] using resolveStep_container
      ["slot", "proposer_index", "parent_root", "state_root", "body"]
      [SszType.desc Slot, SszType.desc ValidatorIndex, SszType.desc Root, SszType.desc Root,
        SszType.desc (BeaconBlockBody preset fork)] "body" 4 _ rfl rfl
  exact getGeneralizedIndex_step named suffix joined

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat]

instance : LawfulSszType (BeaconBlockBody preset fork) :=
  .forkContainer
    (fun gloas => by
      have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
      have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
      by_cases heze : Fork.heze ≤ fork
      · exact ⟨by simp [BeaconBlockBody.activeFields, heze],
          by simp [BeaconBlockBody.activeFields, heze, maxActiveFields], by
          simp [BeaconBlockBody.activeFields, SszFields.descs, altair, capella, gloas, heze,
            not_lt_of_switch gloas, not_lt_of_switch heze]⟩
      · exact ⟨by simp [BeaconBlockBody.activeFields, heze],
          by simp [BeaconBlockBody.activeFields, heze, maxActiveFields], by
          simp [BeaconBlockBody.activeFields, SszFields.descs, altair, capella, gloas, heze,
            not_lt_of_switch gloas, lt_of_not_switch heze]⟩)
    ⟨by
      by_cases altair : Fork.altair ≤ fork <;> by_cases bellatrix : Fork.bellatrix ≤ fork <;>
        by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
        by_cases electra : Fork.pectra ≤ fork <;> by_cases gloas : Fork.glamsterdam ≤ fork <;>
        by_cases heze : Fork.heze ≤ fork <;>
        simp [BeaconBlockBody.names, sinceNames, untilNames, duringNames, SszFields.descs,
          altair, bellatrix, capella, deneb, electra, gloas, heze, not_lt_of_switch,
          lt_of_not_switch],
     by simp [BeaconBlockBody.names],
     BeaconBlockBody.names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (BeaconBlock preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (SignedBeaconBlock preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

end EthLib.Consensus
