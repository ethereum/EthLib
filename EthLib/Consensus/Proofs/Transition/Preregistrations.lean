module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.Preregistrations

/-!
# Proofs: the preregistrations of PQ

A preregistration request changes only the records of its kind.

The expiry of the records changes only the records.

A deposit that meets a record changes only the records of validators.

A request stores a record with its key, its credentials and, for a validator, its VRF root.

A validator request stores one when the list has room, the key has none, and no validator holds it.

It also needs that no pending deposit names the key.

A builder request stores one when the list has room, the key has none, and no builder holds it.

Each request, each deposit that uses a record and the expiry keep at most one record per key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

open Cryptography.Xmss

/-- A validator preregistration request changes only the records of validators. -/
theorem processValidatorPreregistrationRequest_eq {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state pq request = .ok after) :
    ∃ records, after = { state with validatorPreregistrations := records } := by
  unfold processValidatorPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact ⟨state.validatorPreregistrations, rfl⟩)
    | (cases computed; exact ⟨_, rfl⟩)
    | (cases computed; done)

/-- A builder preregistration request changes only the records of builders. -/
theorem processBuilderPreregistrationRequest_eq {pq : .pq ≤ fork}
    {request : BuilderPreregistrationRequest}
    (computed : processBuilderPreregistrationRequest state pq request = .ok after) :
    ∃ records, after = { state with builderPreregistrations := records } := by
  unfold processBuilderPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact ⟨state.builderPreregistrations, rfl⟩)
    | (cases computed; exact ⟨_, rfl⟩)
    | (cases computed; done)

/-- The expiry of the preregistrations changes only the records. -/
theorem processPreregistrationExpiry_eq (state : BeaconState preset fork) :
    ∃ validators builders, processPreregistrationExpiry state =
      { state with
        validatorPreregistrations := validators
        builderPreregistrations := builders } := by
  unfold processPreregistrationExpiry
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨state.validatorPreregistrations, state.builderPreregistrations, rfl⟩

/-- Before PQ the expiry of the preregistrations changes nothing. -/
theorem processPreregistrationExpiry_of_lt_pq (early : fork < .pq)
    (state : BeaconState preset fork) : processPreregistrationExpiry state = state := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [processPreregistrationExpiry, notPq, ↓reduceDIte]

/-- A deposit that meets a record changes only the records of validators. -/
theorem usePreregistration_eq {request : DepositRequest}
    (computed : usePreregistration state request = some after) :
    ∃ records, after = { state with validatorPreregistrations := records } := by
  unfold usePreregistration at computed
  split at computed
  · dsimp only at computed
    split at computed
    · split at computed
      · cases computed
        exact ⟨_, rfl⟩
      · cases computed
    · cases computed
      exact ⟨state.validatorPreregistrations, rfl⟩
  · cases computed
    exact ⟨state.validatorPreregistrations, rfl⟩

/-- Before PQ a deposit meets no record. -/
theorem usePreregistration_of_lt_pq (early : fork < .pq) (request : DepositRequest) :
    usePreregistration state request = some state := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [usePreregistration, notPq, ↓reduceDIte]

/-- Only from PQ can a preregistration reject a deposit request. -/
theorem pq_le_of_usePreregistration_eq_none {request : DepositRequest}
    (rejected : usePreregistration state request = none) : .pq ≤ fork := by
  apply Nat.le_of_not_lt
  intro early
  rw [usePreregistration_of_lt_pq early] at rejected
  cases rejected

/-! ## The records that the requests store -/

/-- A pending deposit names a leanXMSS key when the key of some deposit of the queue derives it. -/
theorem isPendingXmssKey_iff {pending : Array PendingDeposit} {pubkey : XMSSPubkey} :
    isPendingXmssKey pending pubkey = true ↔
      ∃ deposit ∈ pending, computeDepositPubkey deposit.pubkey.bytes = pubkey := by
  simp only [isPendingXmssKey, Array.any_eq_true', beq_iff_eq]

/-- Some element has the key exactly when not every element has another key. -/
private theorem any_key_eq_true_iff {α : Type} {xs : Array α} {key : α → XMSSPubkey}
    {pubkey : XMSSPubkey} :
    (xs.any fun x => key x == pubkey) = true ↔ ¬∀ x ∈ xs, key x ≠ pubkey := by
  simp only [Array.any_eq_true', beq_iff_eq]
  exact ⟨fun ⟨x, member, same⟩ all => all x member same,
    fun none => Classical.byContradiction fun some => none fun x member same =>
      some ⟨x, member, same⟩⟩

/-- A validator preregistration request stores its record exactly when:

- the list has room below `PREREGISTRATIONS_LIMIT`;
- no record has its key;
- no validator holds its key, in the request form of the registry;
- and no pending deposit names its key.

The record carries the key, the credentials and the VRF root of the request.

It expires `PREREGISTRATION_EXPIRY_EPOCHS` after the current epoch, which must fit in 64 bits.

A request that fails one of these checks leaves the state as it is. -/
theorem processValidatorPreregistrationRequest_eq_ok_iff {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest} :
    processValidatorPreregistrationRequest state pq request = .ok after ↔
      ((state.validatorPreregistrations pq).data.size < preset.PREREGISTRATIONS_LIMIT.toNat ∧
          (∀ record ∈ (state.validatorPreregistrations pq).data,
            record.pubkey ≠ request.pubkey) ∧
          findValidatorByPubkey state (requestPubkey request.pubkey) = none ∧
          isPendingXmssKey (state.pendingDeposits (Nat.le_trans (by decide) pq)).data
            request.pubkey = false ∧
          (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64 ∧
          after = { state with validatorPreregistrations := fun _ =>
            ⟨(state.validatorPreregistrations pq).data.push
              ⟨request.pubkey, request.withdrawalCredentials, request.vrfRoot,
                getCurrentEpoch state + preset.PREREGISTRATION_EXPIRY_EPOCHS⟩⟩ }) ∨
        (¬((state.validatorPreregistrations pq).data.size < preset.PREREGISTRATIONS_LIMIT.toNat ∧
            (∀ record ∈ (state.validatorPreregistrations pq).data,
              record.pubkey ≠ request.pubkey) ∧
            findValidatorByPubkey state (requestPubkey request.pubkey) = none ∧
            isPendingXmssKey (state.pendingDeposits (Nat.le_trans (by decide) pq)).data
              request.pubkey = false) ∧
          after = state) := by
  unfold processValidatorPreregistrationRequest
  simp only [bind, Except.bind, pure, Except.pure, liftAccessor, liftArith,
    any_key_eq_true_iff, Option.isSome_iff_ne_none]
  by_cases fits :
      (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64
  · rw [Uint64.addChecked_of_lt fits]
    simp only [Except.mapError]
    repeat' split
    all_goals grind
  · simp only [Uint64.addChecked, fits, ↓reduceIte, Except.mapError]
    repeat' split
    all_goals grind

/-- A validator preregistration request fails only when it would store a record past 64 bits.

That is a record whose expiry epoch overflows. -/
theorem processValidatorPreregistrationRequest_eq_error_iff {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest} {error : TransitionError} :
    processValidatorPreregistrationRequest state pq request = .error error ↔
      (state.validatorPreregistrations pq).data.size < preset.PREREGISTRATIONS_LIMIT.toNat ∧
        (∀ record ∈ (state.validatorPreregistrations pq).data, record.pubkey ≠ request.pubkey) ∧
        findValidatorByPubkey state (requestPubkey request.pubkey) = none ∧
        isPendingXmssKey (state.pendingDeposits (Nat.le_trans (by decide) pq)).data
          request.pubkey = false ∧
        2 ^ 64 ≤ (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat ∧
        error = .accessor (.arith .overflow) := by
  unfold processValidatorPreregistrationRequest
  simp only [bind, Except.bind, pure, Except.pure, liftAccessor, liftArith,
    any_key_eq_true_iff, Option.isSome_iff_ne_none]
  by_cases fits :
      (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64
  · rw [Uint64.addChecked_of_lt fits]
    simp only [Except.mapError]
    repeat' split
    all_goals grind
  · simp only [Uint64.addChecked, fits, ↓reduceIte, Except.mapError]
    repeat' split
    all_goals grind

/-- A builder preregistration request stores its record exactly when:

- the list has room below `PREREGISTRATIONS_LIMIT`;
- no record has its key;
- and no builder holds its key, in the request form of the registry.

The record carries the key and the credentials of the request.

It expires `PREREGISTRATION_EXPIRY_EPOCHS` after the current epoch, which must fit in 64 bits.

A request that fails one of these checks leaves the state as it is. -/
theorem processBuilderPreregistrationRequest_eq_ok_iff {pq : .pq ≤ fork}
    {request : BuilderPreregistrationRequest} :
    processBuilderPreregistrationRequest state pq request = .ok after ↔
      ((state.builderPreregistrations pq).data.size < preset.PREREGISTRATIONS_LIMIT.toNat ∧
          (∀ record ∈ (state.builderPreregistrations pq).data, record.pubkey ≠ request.pubkey) ∧
          findBuilderByPubkey state (Nat.le_trans (by decide) pq)
            (requestPubkey request.pubkey) = none ∧
          (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64 ∧
          after = { state with builderPreregistrations := fun _ =>
            ⟨(state.builderPreregistrations pq).data.push
              ⟨request.pubkey, request.withdrawalCredentials,
                getCurrentEpoch state + preset.PREREGISTRATION_EXPIRY_EPOCHS⟩⟩ }) ∨
        (¬((state.builderPreregistrations pq).data.size < preset.PREREGISTRATIONS_LIMIT.toNat ∧
            (∀ record ∈ (state.builderPreregistrations pq).data,
              record.pubkey ≠ request.pubkey) ∧
            findBuilderByPubkey state (Nat.le_trans (by decide) pq)
              (requestPubkey request.pubkey) = none) ∧
          after = state) := by
  unfold processBuilderPreregistrationRequest
  simp only [bind, Except.bind, pure, Except.pure, liftAccessor, liftArith,
    any_key_eq_true_iff, Option.isSome_iff_ne_none]
  by_cases fits :
      (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64
  · rw [Uint64.addChecked_of_lt fits]
    simp only [Except.mapError]
    repeat' split
    all_goals grind
  · simp only [Uint64.addChecked, fits, ↓reduceIte, Except.mapError]
    repeat' split
    all_goals grind

/-- A builder preregistration request fails only when it would store a record past 64 bits. -/
theorem processBuilderPreregistrationRequest_eq_error_iff {pq : .pq ≤ fork}
    {request : BuilderPreregistrationRequest} {error : TransitionError} :
    processBuilderPreregistrationRequest state pq request = .error error ↔
      (state.builderPreregistrations pq).data.size < preset.PREREGISTRATIONS_LIMIT.toNat ∧
        (∀ record ∈ (state.builderPreregistrations pq).data, record.pubkey ≠ request.pubkey) ∧
        findBuilderByPubkey state (Nat.le_trans (by decide) pq)
          (requestPubkey request.pubkey) = none ∧
        2 ^ 64 ≤ (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat ∧
        error = .accessor (.arith .overflow) := by
  unfold processBuilderPreregistrationRequest
  simp only [bind, Except.bind, pure, Except.pure, liftAccessor, liftArith,
    any_key_eq_true_iff, Option.isSome_iff_ne_none]
  by_cases fits :
      (getCurrentEpoch state).toNat + preset.PREREGISTRATION_EXPIRY_EPOCHS.toNat < 2 ^ 64
  · rw [Uint64.addChecked_of_lt fits]
    simp only [Except.mapError]
    repeat' split
    all_goals grind
  · simp only [Uint64.addChecked, fits, ↓reduceIte, Except.mapError]
    repeat' split
    all_goals grind

/-! ## At most one record per key -/

/-- Pushing an element with a new key keeps the keys distinct. -/
private theorem nodup_map_push {α : Type} {xs : Array α} {key : α → XMSSPubkey} {x : α}
    (nodup : (xs.toList.map key).Nodup) (fresh : ∀ y ∈ xs, key y ≠ key x) :
    ((xs.push x).toList.map key).Nodup := by
  rw [Array.toList_push, List.map_append, List.nodup_append]
  refine ⟨nodup, by simp, ?_⟩
  simp only [List.mem_map, Array.mem_toList_iff, List.mem_singleton]
  rintro _ ⟨y, member, rfl⟩ _ ⟨_, rfl, rfl⟩
  exact fresh y member

/-- Filtering keeps the keys distinct. -/
private theorem nodup_map_filter {α : Type} {xs : Array α} {key : α → XMSSPubkey}
    {keep : α → Bool} (nodup : (xs.toList.map key).Nodup) :
    ((xs.filter keep).toList.map key).Nodup := by
  rw [Array.toList_filter]
  exact nodup.sublist ((List.filter_sublist).map _)

/-- A validator preregistration request keeps the keys of the records distinct. -/
theorem processValidatorPreregistrationRequest_pubkeys_nodup {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state pq request = .ok after)
    (nodup : ((state.validatorPreregistrations pq).data.toList.map (·.pubkey)).Nodup) :
    ((after.validatorPreregistrations pq).data.toList.map (·.pubkey)).Nodup := by
  rcases processValidatorPreregistrationRequest_eq_ok_iff.mp computed with
    ⟨_, fresh, _, _, _, rfl⟩ | ⟨_, rfl⟩
  · exact nodup_map_push nodup fresh
  · exact nodup

/-- A builder preregistration request keeps the keys of the records distinct. -/
theorem processBuilderPreregistrationRequest_pubkeys_nodup {pq : .pq ≤ fork}
    {request : BuilderPreregistrationRequest}
    (computed : processBuilderPreregistrationRequest state pq request = .ok after)
    (nodup : ((state.builderPreregistrations pq).data.toList.map (·.pubkey)).Nodup) :
    ((after.builderPreregistrations pq).data.toList.map (·.pubkey)).Nodup := by
  rcases processBuilderPreregistrationRequest_eq_ok_iff.mp computed with
    ⟨_, fresh, _, _, rfl⟩ | ⟨_, rfl⟩
  · exact nodup_map_push nodup fresh
  · exact nodup

/-- A deposit that meets a record keeps the keys of the records distinct. -/
theorem usePreregistration_pubkeys_nodup (pq : .pq ≤ fork) {request : DepositRequest}
    (computed : usePreregistration state request = some after)
    (nodup : ((state.validatorPreregistrations pq).data.toList.map (·.pubkey)).Nodup) :
    ((after.validatorPreregistrations pq).data.toList.map (·.pubkey)).Nodup := by
  unfold usePreregistration at computed
  simp only [pq, ↓reduceDIte] at computed
  split at computed
  · split at computed
    · cases computed
      exact nodup_map_filter nodup
    · cases computed
  · cases computed
    exact nodup

/-- A builder deposit that meets a record keeps the keys of the records distinct. -/
theorem useBuilderPreregistration_pubkeys_nodup (pq : .pq ≤ fork)
    {request : BuilderDepositRequest}
    (computed : useBuilderPreregistration state request = some after)
    (nodup : ((state.builderPreregistrations pq).data.toList.map (·.pubkey)).Nodup) :
    ((after.builderPreregistrations pq).data.toList.map (·.pubkey)).Nodup := by
  unfold useBuilderPreregistration at computed
  simp only [pq, ↓reduceDIte] at computed
  split at computed
  · split at computed
    · cases computed
      exact nodup_map_filter nodup
    · cases computed
  · cases computed
    exact nodup

/-- The expiry of the records keeps the keys of each list distinct. -/
theorem processPreregistrationExpiry_pubkeys_nodup (pq : .pq ≤ fork)
    (validators : ((state.validatorPreregistrations pq).data.toList.map (·.pubkey)).Nodup)
    (builders : ((state.builderPreregistrations pq).data.toList.map (·.pubkey)).Nodup) :
    (((processPreregistrationExpiry state).validatorPreregistrations pq).data.toList.map
        (·.pubkey)).Nodup ∧
      (((processPreregistrationExpiry state).builderPreregistrations pq).data.toList.map
        (·.pubkey)).Nodup := by
  unfold processPreregistrationExpiry
  simp only [pq, ↓reduceDIte]
  exact ⟨nodup_map_filter validators, nodup_map_filter builders⟩

/-! ## The deposits that a record rejects -/

/-- A record rejects a deposit request exactly from PQ, when its key derives the key of a record.

The request then has other credentials, or a signature field that starts with another VRF root. -/
theorem usePreregistration_eq_none_iff {request : DepositRequest} :
    usePreregistration state request = none ↔
      ∃ (pq : .pq ≤ fork) (record : ValidatorPreregistration),
        (state.validatorPreregistrations pq).data.find?
            (·.pubkey == computeDepositPubkey request.pubkey.bytes) = some record ∧
          ¬(request.withdrawalCredentials = record.withdrawalCredentials ∧
            (Vector.ofFn fun i : Fin 32 => request.signature[i.val]) = record.vrfRoot) := by
  constructor
  · intro rejected
    unfold usePreregistration at rejected
    split at rejected
    · rename_i pq
      dsimp only at rejected
      split at rejected
      · rename_i record found
        split at rejected
        · cases rejected
        · exact ⟨pq, record, found, by assumption⟩
      · cases rejected
    · cases rejected
  · rintro ⟨pq, record, found, differs⟩
    simp only [usePreregistration, pq, ↓reduceDIte, found, differs, ↓reduceIte]

end EthLib.Consensus
