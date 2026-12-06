module

public import EthLib.Consensus.Containers.Operations
public import EthLib.Consensus.Proofs.Types
public import EthLib.Cryptography.Kzg.Constants
public import EthLib.Serialization.Proofs.Ssz.Typed.Basic
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
public import EthLib.Serialization.Proofs.Ssz.Typed.Container
public import EthLib.Serialization.Proofs.Ssz.Typed.Rooted
public import EthLib.Serialization.Proofs.Ssz.Typed.Since
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingDomain

/-!
# Proofs: the shared containers of the beacon chain are lawful

Each container has distinct field names, and converts to and from the tuple of its fields.

So its bytes decode back to it, and two values with one encoding are equal.

A vector whose length comes from the preset needs that length to be positive.

A summary of a span of slots has the root of the batch of that span.

A header, a checkpoint or a vote has no list, so every variable-size count in it fits its word.
-/

@[expose] public section

namespace EthLib.Consensus

open Serialization.Ssz

instance : NeZero Cryptography.Kzg.Constants.BYTES_PER_BLOB := ⟨by decide⟩

instance : LawfulSszType ForkVersions := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType Checkpoint := .container (by decide) (fun _ => rfl) (fun _ => rfl)

-- The laws of a leanXMSS key live here, since the proofs of its module import leanVM.

/-- A leanXMSS key encodes, decodes and roots as its bytes. -/
instance : LawfulSszType XMSSPubkey :=
  .wrapper XMSSPubkey.mk XMSSPubkey.bytes (fun _ => rfl) (fun _ => rfl)

namespace Validator

/-- In the layout of Phase 0, a validator is a lawful projection that omits its PQ fields. -/
theorem lawful_sszPhase0 : @LawfulSszProjection Validator sszPhase0 :=
  LawfulSszProjection.container (by decide) (fun _ => rfl)

/-- In the layout of PQ, a validator is a lawful projection that omits its BLS key. -/
theorem lawful_sszPq : @LawfulSszProjection Validator sszPq :=
  LawfulSszProjection.container (by decide) (fun _ => rfl)

/-- At every fork, the layout of a validator in the registry is a lawful projection. -/
instance lawful_sszAt {fork : Base.Fork} : @LawfulSszProjection Validator (sszAt fork) := by
  by_cases pq : Base.Fork.pq ≤ fork
  · rw [show sszAt fork = sszPq from ite_eq_left pq]
    exact lawful_sszPq
  · rw [show sszAt fork = sszPhase0 from ite_eq_right pq]
    exact lawful_sszPhase0

/-- A validator whose omitted fields are zero reads back from its value in its fork's layout. -/
theorem ofValue_toValue_sszAt {fork : Base.Fork} {validator : Validator}
    (keys : validator.KeysAt fork) :
    @SszType.ofValue _ (sszAt fork) (@SszType.toValue _ (sszAt fork) validator) =
      .ok validator := by
  unfold KeysAt at keys
  by_cases pq : Base.Fork.pq ≤ fork
  · rw [show sszAt fork = sszPq from ite_eq_left pq]
    rw [ite_eq_left pq] at keys
    cases validator
    simp_all [SszType.toValue, SszType.ofValue, LawfulSszFields.ofValues_toValues, Functor.map,
      Except.map]
  · rw [show sszAt fork = sszPhase0 from ite_eq_right pq]
    rw [ite_eq_right pq] at keys
    cases validator
    simp_all [SszType.toValue, SszType.ofValue, LawfulSszFields.ofValues_toValues, Functor.map,
      Except.map]

end Validator

instance : LawfulSszType AttestationData := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance {preset : Preset} : LawfulSszType (PendingAttestation preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType Eth1Data := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance {preset : Preset} [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat] :
    LawfulSszType (HistoricalBatch preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType DepositMessage := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType DepositData := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BeaconBlockHeader :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-- A message and the two signature fields of a signed container give two SSZ fields. -/
theorem SszFields.descs_signed_length (fork : Base.Fork) {α : Type} [SszType α] :
    (SszFields.descs (α × Base.Until .pq fork Cryptography.Bls.BLSSignature ×
      Base.Since .pq fork XMSSSignature)).length = 2 := by
  by_cases before : fork < .pq
  · have absent : ¬Base.Fork.pq ≤ fork := Nat.not_le.mpr before
    simp [SszFields.descs, before, absent]
  · have present : Base.Fork.pq ≤ fork := Nat.le_of_not_lt before
    simp [SszFields.descs, before, present]

instance {fork : Base.Fork} : LawfulSszType (SignedBeaconBlockHeader fork) :=
  .container ⟨by rw [SszFields.descs_signed_length]; rfl, by simp, by decide⟩ (fun _ => rfl)
    (fun _ => rfl)

/-- A container with no list mixes in no count, so every value of it is sized. -/
instance : SszType.AlwaysSized Checkpoint := .of_countsBounded (by decide)

/-- At every fork, the layout of a validator in the registry has no list, so it is sized. -/
instance Validator.alwaysSized_sszAt {fork : Base.Fork} :
    @SszType.AlwaysSized Validator (sszAt fork) := by
  by_cases pq : Base.Fork.pq ≤ fork
  · rw [show sszAt fork = sszPq from ite_eq_left pq]
    exact @SszType.AlwaysSized.of_countsBounded Validator sszPq Validator.lawful_sszPq (by decide)
  · rw [show sszAt fork = sszPhase0 from ite_eq_right pq]
    exact @SszType.AlwaysSized.of_countsBounded Validator sszPhase0 Validator.lawful_sszPhase0
      (by decide)

@[inherit_doc instAlwaysSizedCheckpoint]
instance : SszType.AlwaysSized AttestationData := .of_countsBounded (by decide)

@[inherit_doc instAlwaysSizedCheckpoint]
instance : SszType.AlwaysSized Eth1Data := .of_countsBounded (by decide)

@[inherit_doc instAlwaysSizedCheckpoint]
instance : SszType.AlwaysSized DepositMessage := .of_countsBounded (by decide)

@[inherit_doc instAlwaysSizedCheckpoint]
instance : SszType.AlwaysSized DepositData := .of_countsBounded (by decide)

@[inherit_doc instAlwaysSizedCheckpoint]
instance : SszType.AlwaysSized BeaconBlockHeader := .of_countsBounded (by decide)

@[inherit_doc instAlwaysSizedCheckpoint]
instance {fork : Base.Fork} : SszType.AlwaysSized (SignedBeaconBlockHeader fork) := by
  cases fork <;> exact .of_countsBounded (by decide)

instance : LawfulSszType Eth1Block := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance {fork : Base.Fork} : LawfulSszType (ProposerSlashing fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType Deposit := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType VoluntaryExit := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType SignedVoluntaryExit :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType HistoricalSummary :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BLSToExecutionChange :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType SignedBLSToExecutionChange :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-! ## Historical summaries -/

/-- A summary of a span of slots has the root of the batch of that span.

The summary holds the root of the block roots, then the root of the state roots.

Its fields are the roots of the fields of the batch, so both merkleize the same two chunks. -/
theorem hashTreeRoot_historicalSummary {preset : Preset} {batch : HistoricalBatch preset}
    {blocks states : Root} (blocksRooted : SszType.hashTreeRoot batch.blockRoots = .ok blocks)
    (statesRooted : SszType.hashTreeRoot batch.stateRoots = .ok states) :
    SszType.hashTreeRoot
        ({ blockSummaryRoot := blocks, stateSummaryRoot := states } : HistoricalSummary) =
      SszType.hashTreeRoot batch := by
  simp only [SszType.hashTreeRoot, bind, Except.bind] at blocksRooted statesRooted ⊢
  cases blocksNode : SszType.root batch.blockRoots with
  | error fault => simp [blocksNode] at blocksRooted
  | ok blocksBytes =>
  cases statesNode : SszType.root batch.stateRoots with
  | error fault => simp [statesNode] at statesRooted
  | ok statesBytes =>
  simp only [blocksNode, statesNode] at blocksRooted statesRooted
  simp only [SszType.root, Except.ok.injEq] at blocksNode statesNode
  have chunk : ∀ root : Root,
      hashTreeRoot (.byteVector 32) (.bytes ⟨root.toArray⟩) = .ok ⟨root.toArray⟩ :=
    fun root => hashTreeRoot_chunk (by simp [bytesPerChunk])
  simp only [SszType.root, SszFields.roots, summaryRoot, blocksNode, statesNode,
    toChunk_ok_iff.mp blocksRooted, toChunk_ok_iff.mp statesRooted, chunk, bind, Except.bind, pure,
    Except.pure, List.map]
  rw [hashTreeRoot_container_names]

/-- Every variable-size count of a block header fits its 256-bit word, since it has no list. -/
theorem BeaconBlockHeader.commitmentSized (header : BeaconBlockHeader) :
    CommitmentSized (SszType.desc BeaconBlockHeader) (SszType.toValue header) := by
  refine .container fun pair member => ?_
  simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues] at member
  repeat' rcases member with rfl | member
  all_goals first | exact .byteVector _ _ | exact .uint _ _

/-- Every variable-size count of a checkpoint fits its 256-bit word, since it has no list. -/
theorem Checkpoint.commitmentSized (checkpoint : Checkpoint) :
    CommitmentSized (SszType.desc Checkpoint) (SszType.toValue checkpoint) := by
  refine .container fun pair member => ?_
  simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues] at member
  repeat' rcases member with rfl | member
  all_goals first | exact .byteVector _ _ | exact .uint _ _

/-- Every variable-size count of a vote fits its 256-bit word, since it has no list. -/
theorem AttestationData.commitmentSized (data : AttestationData) :
    CommitmentSized (SszType.desc AttestationData) (SszType.toValue data) := by
  refine .container fun pair member => ?_
  simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues] at member
  repeat' rcases member with rfl | member
  all_goals first
    | exact .byteVector _ _
    | exact .uint _ _
    | exact Checkpoint.commitmentSized _

end EthLib.Consensus
