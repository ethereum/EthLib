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
      "parent_execution_requests", "proof"] : List String).Nodup := by decide
  refine all.sublist ?_
  unfold BeaconBlockBody.names
  exact (((((((((((((List.Sublist.refl _).append (untilNames_sublist _)).append
    (List.Sublist.refl _)).append (untilNames_sublist _)).append (untilNames_sublist _)).append
    (duringNames_sublist _)).append (duringNames_sublist _)).append (duringNames_sublist _)).append
    (duringNames_sublist _)).append (duringNames_sublist _)).append (sinceNames_sublist _)).append
    (duringNames_sublist _)).append (sinceNames_sublist _)).append (sinceNames_sublist _)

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
theorem BeaconBlockBody.names_hegota :
    BeaconBlockBody.names .hegota =
      ["randao_reveal", "graffiti", "proposer_slashings", "attester_slashings", "attestations",
        "voluntary_exits", "sync_aggregate", "bls_to_execution_changes",
        "signed_execution_payload_bid", "payload_attestations", "parent_execution_requests"] := by
  decide

/-- At PQ, four fields leave the body.

They are the voluntary exits, the sync aggregate, the changes of credentials and the payload votes.

The proof of the signatures of the attestations joins it last. -/
theorem BeaconBlockBody.names_pq :
    BeaconBlockBody.names .pq =
      ["randao_reveal", "graffiti", "proposer_slashings", "attester_slashings", "attestations",
        "signed_execution_payload_bid", "parent_execution_requests", "proof"] := by
  decide

/-- The place of a named field in the tree of a progressive container, if it has that field.

The layout and the names are those of the container. -/
def fieldPlace (active : List Bool) (names : List String) (name : String) : Option Nat :=
  if name ∈ names then activePosition active (names.idxOf name) else none

/-- Every field of a body at Heze sits at the place it has at Gloas.

So a proof of one of these fields against a Gloas body root keeps its path at Heze. -/
theorem BeaconBlockBody.fieldPlace_hegota :
    ∀ name ∈ BeaconBlockBody.names .hegota,
      fieldPlace (BeaconBlockBody.activeFields .hegota) (BeaconBlockBody.names .hegota) name =
        fieldPlace (BeaconBlockBody.activeFields .glamsterdam)
          (BeaconBlockBody.names .glamsterdam) name := by
  decide

/-- At Gloas, the vote on the deposit contract and the deposits sit at places 1 and 6.

Those places are the gaps of the Heze layout. -/
theorem BeaconBlockBody.fieldPlace_removed_hegota :
    fieldPlace (BeaconBlockBody.activeFields .glamsterdam) (BeaconBlockBody.names .glamsterdam)
        "eth1_data" = some 1 ∧
      fieldPlace (BeaconBlockBody.activeFields .glamsterdam)
        (BeaconBlockBody.names .glamsterdam) "deposits" = some 6 ∧
      (BeaconBlockBody.activeFields .hegota)[1]? = some false ∧
      (BeaconBlockBody.activeFields .hegota)[6]? = some false := by
  decide

/-- Every field of a body at PQ but the proof sits at the place it has at Gloas. -/
theorem BeaconBlockBody.fieldPlace_pq :
    ∀ name ∈ BeaconBlockBody.names .pq, name ≠ "proof" →
      fieldPlace (BeaconBlockBody.activeFields .pq) (BeaconBlockBody.names .pq) name =
        fieldPlace (BeaconBlockBody.activeFields .glamsterdam)
          (BeaconBlockBody.names .glamsterdam) name := by
  decide

/-- At Gloas, four fields sit at places 7, 8, 9 and 11, counted from 0.

They are the voluntary exits, the sync aggregate, the changes of credentials and the payload votes.

Those places are gaps of the PQ layout. -/
theorem BeaconBlockBody.fieldPlace_removed_pq :
    fieldPlace (BeaconBlockBody.activeFields .glamsterdam) (BeaconBlockBody.names .glamsterdam)
        "voluntary_exits" = some 7 ∧
      fieldPlace (BeaconBlockBody.activeFields .glamsterdam)
        (BeaconBlockBody.names .glamsterdam) "sync_aggregate" = some 8 ∧
      fieldPlace (BeaconBlockBody.activeFields .glamsterdam)
        (BeaconBlockBody.names .glamsterdam) "bls_to_execution_changes" = some 9 ∧
      fieldPlace (BeaconBlockBody.activeFields .glamsterdam)
        (BeaconBlockBody.names .glamsterdam) "payload_attestations" = some 11 ∧
      (BeaconBlockBody.activeFields .pq)[7]? = some false ∧
      (BeaconBlockBody.activeFields .pq)[8]? = some false ∧
      (BeaconBlockBody.activeFields .pq)[9]? = some false ∧
      (BeaconBlockBody.activeFields .pq)[11]? = some false := by
  decide

/-- At PQ, the proof of the signatures of the attestations sits at place 13, counted from 0.

The Gloas layout has no place 13, so the proof moves no field of Gloas. -/
theorem BeaconBlockBody.fieldPlace_proof_pq :
    fieldPlace (BeaconBlockBody.activeFields .pq) (BeaconBlockBody.names .pq) "proof" = some 13 ∧
      (BeaconBlockBody.activeFields .glamsterdam).length = 13 := by
  decide

/-- Every field of the requests at Heze sits at the place it has at PQ. -/
theorem ExecutionRequests.fieldPlace_pq :
    ∀ name ∈ ExecutionRequests.names .hegota,
      fieldPlace (ExecutionRequests.activeFields .pq) (ExecutionRequests.names .pq) name =
        fieldPlace (ExecutionRequests.activeFields .hegota) (ExecutionRequests.names .hegota)
          name := by
  decide

/-- At PQ, the voluntary exit requests sit at place 7, of 8 places. -/
theorem ExecutionRequests.fieldPlace_voluntaryExits_pq :
    fieldPlace (ExecutionRequests.activeFields .pq) (ExecutionRequests.names .pq)
        "voluntary_exits" = some 7 ∧
      (ExecutionRequests.activeFields .pq).length = 8 := by
  decide

/-- Two progressive containers that put a named field at one place address it at one node.

Each container has as many field types as names. -/
theorem getGeneralizedIndex_eq_of_fieldPlace {leftActive rightActive : List Bool}
    {leftNames rightNames : List String} {leftFields rightFields : List Desc} {name : String}
    {place : Nat}
    -- The left container has as many field types as names.
    (leftSized : leftFields.length = leftNames.length)
    -- The right container has as many field types as names.
    (rightSized : rightFields.length = rightNames.length)
    -- The left container puts the named field at the place.
    (leftPlaced : fieldPlace leftActive leftNames name = some place)
    -- The right container puts the named field at the same place.
    (rightPlaced : fieldPlace rightActive rightNames name = some place) :
    -- The path to the named field gives the same generalized index in both containers.
    getGeneralizedIndex (.progressiveContainer leftActive leftNames leftFields) [.field name] =
      getGeneralizedIndex (.progressiveContainer rightActive rightNames rightFields)
        [.field name] := by
  unfold fieldPlace at leftPlaced rightPlaced
  split at leftPlaced <;> split at rightPlaced <;> try contradiction
  rename_i leftIn rightIn
  have leftBound : leftNames.idxOf name < leftFields.length :=
    leftSized ▸ List.idxOf_lt_length_of_mem leftIn
  have rightBound : rightNames.idxOf name < rightFields.length :=
    rightSized ▸ List.idxOf_lt_length_of_mem rightIn
  rw [progressiveContainer_field_index (position := place) (idxOf?_of_mem leftIn)
      (List.getElem?_eq_getElem leftBound) (by simp [layoutPosition, leftPlaced]),
    progressiveContainer_field_index (position := place) (idxOf?_of_mem rightIn)
      (List.getElem?_eq_getElem rightBound) (by simp [layoutPosition, rightPlaced])]

/-- Every field of a body at Heze has the generalized index it has at Gloas, at every preset. -/
theorem BeaconBlockBody.getGeneralizedIndex_hegota {name : String}
    (kept : name ∈ BeaconBlockBody.names .hegota) :
    SszType.getGeneralizedIndex (BeaconBlockBody preset .hegota) [.field name] =
      SszType.getGeneralizedIndex (BeaconBlockBody preset .glamsterdam) [.field name] := by
  have placed : ∀ name ∈ BeaconBlockBody.names .hegota,
      (fieldPlace (BeaconBlockBody.activeFields .hegota) (BeaconBlockBody.names .hegota)
        name).isSome := by
    decide
  obtain ⟨place, found⟩ := Option.isSome_iff_exists.mp (placed name kept)
  unfold SszType.getGeneralizedIndex
  refine getGeneralizedIndex_eq_of_fieldPlace (leftActive := BeaconBlockBody.activeFields .hegota)
    (rightActive := BeaconBlockBody.activeFields .glamsterdam) ?_ ?_ found
    ((BeaconBlockBody.fieldPlace_hegota name kept) ▸ found) <;> rfl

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
  have heze : ¬Fork.hegota ≤ fork := fun later => gloas (Nat.le_trans (by decide) later)
  have beforeHeze : fork < .hegota := Nat.lt_of_not_le heze
  have beforePq : fork < .pq := Nat.lt_trans beforeHeze (by decide)
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt beforePq
  have product : ∀ x y : UInt64, x.toNat * y.toNat < 2 ^ 256 := fun x y =>
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (UInt64.toNat_lt x) (UInt64.toNat_lt y))
      (by decide)
  -- The lists of the fork and their limits.
  have sszList : ∀ {α : Type} [SszType α] {n : Nat}, (SszType.desc (SszList α n)).countsBounded
      = (decide (n < 2 ^ 256) && (SszType.desc α).countsBounded) := rfl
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
      simp [gloas, electra, beforePq, SszType.container, SszFields.descs, Desc.countsBounded,
        Desc.allCountsBounded, forkBitlist, attesters] <;> decide
  have indexed : (SszType.desc (IndexedAttestation preset fork)).countsBounded = true := by
    unfold SszType.desc IndexedAttestation.instSszType SszType.forkContainer
    simp [gloas, beforePq, notPq, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, forkList, attesters]
    decide
  have requests : (SszType.desc (ExecutionRequests preset fork)).countsBounded = true := by
    unfold SszType.desc ExecutionRequests.instSszType SszType.forkContainer
    simp [gloas, heze, notPq, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, forkList, bound]
    decide
  have payload := ExecutionPayload.countsBounded_of_lt (preset := preset) before
  unfold SszType.desc BeaconBlockBody.instSszType SszType.forkContainer
  by_cases altair : Fork.altair ≤ fork <;> by_cases bellatrix : Fork.bellatrix ≤ fork <;>
    by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
    by_cases electra : Fork.pectra ≤ fork <;>
    simp [SszType.desc, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, altair, bellatrix, capella, deneb, electra, gloas, before, beforeHeze,
      beforePq, notPq,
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
    simpa [nextPow2, depthFor] using resolveStep_container
      ["slot", "proposer_index", "parent_root", "state_root", "body"]
      [SszType.desc Slot, SszType.desc ValidatorIndex, SszType.desc Root, SszType.desc Root,
        SszType.desc (BeaconBlockBody preset fork)] "body" 4 _ rfl rfl
  exact getGeneralizedIndex_step named suffix joined

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] [NeZero preset.PTC_SIZE.toNat]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]

instance : LawfulSszType (BeaconBlockBody preset fork) :=
  .forkContainer
    (fun gloas => by
      have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
      have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
      by_cases pq : Fork.pq ≤ fork
      · have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
        exact ⟨by simp [BeaconBlockBody.activeFields, pq],
          by simp [BeaconBlockBody.activeFields, pq, maxActiveFields], by
          simp [BeaconBlockBody.activeFields, SszFields.descs, altair, capella, gloas, pq,
            not_lt_of_switch gloas, not_lt_of_switch heze, not_lt_of_switch pq]⟩
      by_cases heze : Fork.hegota ≤ fork
      · exact ⟨by simp [BeaconBlockBody.activeFields, heze, pq],
          by simp [BeaconBlockBody.activeFields, heze, pq, maxActiveFields], by
          simp [BeaconBlockBody.activeFields, SszFields.descs, altair, capella, gloas, heze, pq,
            not_lt_of_switch gloas, not_lt_of_switch heze, lt_of_not_switch pq]⟩
      · exact ⟨by simp [BeaconBlockBody.activeFields, heze, pq],
          by simp [BeaconBlockBody.activeFields, heze, pq, maxActiveFields], by
          simp [BeaconBlockBody.activeFields, SszFields.descs, altair, capella, gloas, heze, pq,
            not_lt_of_switch gloas, lt_of_not_switch heze, lt_of_not_switch pq]⟩)
    ⟨by
      by_cases altair : Fork.altair ≤ fork <;> by_cases bellatrix : Fork.bellatrix ≤ fork <;>
        by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
        by_cases electra : Fork.pectra ≤ fork <;> by_cases gloas : Fork.glamsterdam ≤ fork <;>
        by_cases heze : Fork.hegota ≤ fork <;> by_cases pq : Fork.pq ≤ fork <;>
        simp [BeaconBlockBody.names, sinceNames, untilNames, duringNames, SszFields.descs,
          altair, bellatrix, capella, deneb, electra, gloas, heze, pq, not_lt_of_switch,
          lt_of_not_switch],
     by simp [BeaconBlockBody.names],
     BeaconBlockBody.names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (BeaconBlock preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (SignedBeaconBlock preset fork) :=
  .container ⟨by rw [SszFields.descs_signed_length]; rfl, by simp, by decide⟩ (fun _ => rfl)
    (fun _ => rfl)

end EthLib.Consensus
