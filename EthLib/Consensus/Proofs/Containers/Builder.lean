module

public import EthLib.Consensus.Containers.Builder
public import EthLib.Consensus.Containers.PayloadAttestation
public import EthLib.Consensus.Containers.Requests
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections

/-!
# Proofs: the builder and payload attestation containers are lawful

Each container has distinct field names, and converts to and from its fields.

So its bytes decode back to it.

An aggregated vote and its indexed form are progressive containers that hold their three fields.

A builder deposit request has the layout of a deposit request without its last field, the index.
-/

@[expose] public section

namespace EthLib.Consensus

open Serialization.Ssz

namespace Builder

/-- In the layout of Gloas, a builder is a lawful projection that omits its leanXMSS key. -/
theorem lawful_sszGloas : @LawfulSszProjection Builder sszGloas :=
  LawfulSszProjection.container (by decide) (fun _ => rfl)

/-- In the layout of PQ, a builder is a lawful projection that omits its BLS key. -/
theorem lawful_sszPq : @LawfulSszProjection Builder sszPq :=
  LawfulSszProjection.container (by decide) (fun _ => rfl)

/-- At every fork, the layout of a builder in the registry is a lawful projection. -/
instance lawful_sszAt {fork : Base.Fork} : @LawfulSszProjection Builder (sszAt fork) := by
  by_cases pq : Base.Fork.pq ≤ fork
  · rw [show sszAt fork = sszPq from ite_eq_left pq]
    exact lawful_sszPq
  · rw [show sszAt fork = sszGloas from ite_eq_right pq]
    exact lawful_sszGloas

/-- A builder that holds what its layout gives back reads back from its value at the fork. -/
theorem ofValue_toValue_sszAt {fork : Base.Fork} {builder : Builder}
    (keys : builder.KeysAt fork) :
    @SszType.ofValue _ (sszAt fork) (@SszType.toValue _ (sszAt fork) builder) = .ok builder := by
  unfold KeysAt at keys
  by_cases pq : Base.Fork.pq ≤ fork
  · rw [show sszAt fork = sszPq from ite_eq_left pq]
    rw [ite_eq_left pq] at keys
    cases builder
    simp_all [SszType.toValue, SszType.ofValue, LawfulSszFields.ofValues_toValues, Functor.map,
      Except.map]
  · rw [show sszAt fork = sszGloas from ite_eq_right pq]
    rw [ite_eq_right pq] at keys
    cases builder
    simp_all [SszType.toValue, SszType.ofValue, LawfulSszFields.ofValues_toValues, Functor.map,
      Except.map]

end Builder

/-- At every fork, the registry of builders is a lawful projection. -/
instance {fork : Base.Fork} : LawfulSszProjection (Builders fork) :=
  @ProgressiveList.lawfulProjection Builder (Builder.sszAt fork) Builder.lawful_sszAt

/-- A registry of builders reads back when each builder holds what its layout gives back. -/
theorem Builders.ofValue_toValue_of {fork : Base.Fork} {builders : Builders fork}
    (keys : ∀ builder ∈ builders.data, builder.KeysAt fork) :
    SszType.ofValue (SszType.toValue builders) = .ok builders :=
  @ProgressiveList.ofValue_toValue_of Builder (Builder.sszAt fork) builders
    fun builder member => Builder.ofValue_toValue_sszAt (keys builder member)

instance : LawfulSszType BuilderPendingWithdrawal :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BuilderPendingPayment :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BuilderDepositRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BuilderExitRequest := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType PayloadAttestationData :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance {fork : Base.Fork} : LawfulSszType (PayloadAttestationMessage fork) :=
  .container ⟨by
      by_cases before : fork < .pq
      · have absent : ¬Base.Fork.pq ≤ fork := Nat.not_le.mpr before
        simp [SszFields.descs, before, absent]
      · have present : Base.Fork.pq ≤ fork := Nat.le_of_not_lt before
        simp [SszFields.descs, before, present], by simp, by decide⟩
    (fun _ => rfl) (fun _ => rfl)

instance {preset : Preset} [NeZero preset.PTC_SIZE.toNat] :
    LawfulSszType (PayloadAttestation preset) :=
  .progressiveContainer ⟨rfl, by decide, rfl⟩ ⟨rfl, by simp, by decide⟩ (fun _ => rfl)
    (fun _ => rfl)

-- A payload committee of any fork has a position when both sizes of the preset are positive.
instance {preset : Preset} {fork : Base.Fork} [NeZero preset.PTC_SIZE.toNat]
    [NeZero preset.PTC_SIZE_PQ.toNat] : NeZero (ptcSize preset fork).toNat := by
  unfold ptcSize
  split <;> infer_instance

instance {preset : Preset} : LawfulSszType (IndexedPayloadAttestation preset) :=
  .progressiveContainer ⟨rfl, by decide, rfl⟩ ⟨rfl, by simp, by decide⟩ (fun _ => rfl)
    (fun _ => rfl)

/-- A deposit request has the fields of a builder deposit request, then the index, a uint64. -/
theorem desc_depositRequest {names : List String} {fields : List Desc}
    (builder : SszType.desc BuilderDepositRequest = .container names fields) :
    SszType.desc DepositRequest =
      .container (names ++ ["index"]) (fields ++ [SszType.desc UInt64]) := by
  injection builder with namesEq fieldsEq
  subst namesEq fieldsEq
  rfl

/-- A pending payment holds no list, so every value of it is sized. -/
instance : SszType.AlwaysSized BuilderPendingPayment := .of_countsBounded (by decide)

/-- A committee is a fixed number of indices, so every value of it is sized. -/
instance {preset : Preset} {fork : Base.Fork} [NeZero (ptcSize preset fork).toNat] :
    SszType.AlwaysSized (PayloadTimelinessCommittee preset fork) :=
  .of_countsBounded rfl

end EthLib.Consensus
