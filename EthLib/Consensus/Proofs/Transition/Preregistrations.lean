module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.Preregistrations

/-!
# Proofs: the preregistrations of PQ

A request stores the key and credentials, plus the VRF root for a validator.

A request or deposit that changes the records changes only the records of its kind.

Expiry removes expired records of both kinds.

Requests, deposits and expiry preserve uniqueness of preregistration keys.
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

/-- A validator request needs room in the list and a key absent from the records and registry.

No pending deposit may name the validator key.

The expiry epoch must fit in 64 bits.

A failed check leaves the state as it is. -/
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

/-- A builder request needs room in the list and a key absent from the records and registry.

The expiry epoch must fit in 64 bits.

A failed check leaves the state as it is. -/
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

/-! ## Expiry and deposit binding -/

private def expiryEpochOfBid (state : BeaconState preset fork) (pq : .pq ≤ fork) : Epoch :=
  computeEpochAtSlot preset
    (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot

private def matchesDeposit (request : DepositRequest) (row : ValidatorPreregistration) : Bool :=
  row.pubkey == computeDepositPubkey request.pubkey.bytes

private def isLive (epoch : Epoch) (row : ValidatorPreregistration) : Bool :=
  decide (epoch < row.expiryEpoch)

private def bindingAgrees (request : DepositRequest) (row : ValidatorPreregistration) : Prop :=
  request.withdrawalCredentials = row.withdrawalCredentials ∧
    (Vector.ofFn fun i : Fin 32 => request.signature[i.val]) = row.vrfRoot

private instance (request : DepositRequest) (row : ValidatorPreregistration) :
    Decidable (bindingAgrees request row) := by
  unfold bindingAgrees
  infer_instance

private def eraseDeposit (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : DepositRequest) : BeaconState preset fork :=
  { state with validatorPreregistrations := fun _ =>
    ⟨(state.validatorPreregistrations pq).data.filter (fun row => !matchesDeposit request row)⟩ }

private theorem find?_filter_of_unique {α : Type} {rows : Array α} {key keep : α → Bool}
    {record : α} (found : rows.find? key = some record)
    (unique : ∀ row ∈ rows, key row → row = record) :
    (rows.filter keep).find? key = if keep record then some record else none := by
  by_cases retained : keep record
  · simp only [retained, ↓reduceIte]
    cases read : (rows.filter keep).find? key with
    | none =>
      have member : record ∈ rows.filter keep :=
        Array.mem_filter.mpr ⟨Array.mem_of_find?_eq_some found, retained⟩
      exact False.elim ((Array.find?_eq_none.mp read) record member (Array.find?_some found))
    | some row =>
      have member := Array.mem_of_find?_eq_some read
      exact congrArg some (unique row (Array.mem_filter.mp member).1 (Array.find?_some read))
  · simp only [retained]
    apply Array.find?_eq_none.mpr
    intro row member matched
    have both := Array.mem_filter.mp member
    have eq := unique row both.1 matched
    exact retained (eq ▸ both.2)

private theorem use_none (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : DepositRequest)
    (found : (state.validatorPreregistrations pq).data.find? (matchesDeposit request) = none) :
    usePreregistration state request = some state := by
  unfold matchesDeposit at found
  simp only [usePreregistration, pq, ↓reduceDIte, found]

private theorem use_some (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : DepositRequest) (record : ValidatorPreregistration)
    (found : (state.validatorPreregistrations pq).data.find?
      (matchesDeposit request) = some record) :
    usePreregistration state request =
      if bindingAgrees request record then some (eraseDeposit state pq request) else none := by
  unfold matchesDeposit at found
  simp only [usePreregistration, pq, ↓reduceDIte, found, bindingAgrees, eraseDeposit,
    matchesDeposit, bne]

private theorem expiry_rows (state : BeaconState preset fork) (pq : .pq ≤ fork) :
    ((processPreregistrationExpiry state).validatorPreregistrations pq).data =
      (state.validatorPreregistrations pq).data.filter (isLive (expiryEpochOfBid state pq)) := by
  simp only [processPreregistrationExpiry, pq, ↓reduceDIte, expiryEpochOfBid] <;> rfl

private theorem expiry_erase (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : DepositRequest) :
    processPreregistrationExpiry (eraseDeposit state pq request) =
      eraseDeposit (processPreregistrationExpiry state) pq request := by
  let rows := (state.validatorPreregistrations pq).data
  let keep := isLive (expiryEpochOfBid state pq)
  let other := fun row => !matchesDeposit request row
  have swap : (rows.filter other).filter keep = (rows.filter keep).filter other := by
    simp only [Array.filter_filter, Bool.and_comm]
  simp only [processPreregistrationExpiry, pq, ↓reduceDIte, eraseDeposit]
  exact congrArg (fun entries : Array ValidatorPreregistration =>
    { state with
      validatorPreregistrations := fun _ => ⟨entries⟩
      builderPreregistrations := fun _ =>
        ⟨(state.builderPreregistrations pq).data.filter
          (fun row => expiryEpochOfBid state pq < row.expiryEpoch)⟩ }) swap

/-- Expiry and deposit binding disagree exactly when an expired record rejects the deposit.

The matching record must be unique.

If expiry removes it first, the deposit proceeds with no binding from that record. -/
theorem usePreregistration_expiry_ne_iff (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : DepositRequest) (record : ValidatorPreregistration)
    (found : (state.validatorPreregistrations pq).data.find?
      (fun row => row.pubkey == computeDepositPubkey request.pubkey.bytes) = some record)
    (unique : ∀ row ∈ (state.validatorPreregistrations pq).data,
      (row.pubkey == computeDepositPubkey request.pubkey.bytes) → row = record) :
    (usePreregistration (processPreregistrationExpiry state) request ≠
      (usePreregistration state request).map processPreregistrationExpiry ↔
      record.expiryEpoch ≤ computeEpochAtSlot preset
        (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot ∧
        usePreregistration state request = none) ∧
    (record.expiryEpoch ≤ computeEpochAtSlot preset
        (state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)).slot →
      usePreregistration (processPreregistrationExpiry state) request =
        some (processPreregistrationExpiry state)) := by
  have before := use_some state pq request record found
  have survives := find?_filter_of_unique (keep := isLive (expiryEpochOfBid state pq))
    (key := matchesDeposit request) found unique
  change (_ ↔ record.expiryEpoch ≤ expiryEpochOfBid state pq ∧ _) ∧
    (record.expiryEpoch ≤ expiryEpochOfBid state pq → _)
  by_cases fresh : expiryEpochOfBid state pq < record.expiryEpoch
  · have kept : isLive (expiryEpochOfBid state pq) record := decide_eq_true fresh
    have notStale : ¬record.expiryEpoch ≤ expiryEpochOfBid state pq := UInt64.not_le.mpr fresh
    have filtered : ((processPreregistrationExpiry state).validatorPreregistrations pq).data.find?
        (matchesDeposit request) = some record := by
      rw [expiry_rows, survives]; simp [kept]
    have after := use_some (processPreregistrationExpiry state) pq request record filtered
    constructor
    · rw [after, before]
      by_cases matching : bindingAgrees request record <;>
        simp [matching, expiry_erase, notStale]
    · intro stale
      exact False.elim (notStale stale)
  · have dropped : ¬isLive (expiryEpochOfBid state pq) record := by
      simpa [isLive] using fresh
    have stale : record.expiryEpoch ≤ expiryEpochOfBid state pq := UInt64.not_lt.mp fresh
    have filtered : ((processPreregistrationExpiry state).validatorPreregistrations pq).data.find?
        (matchesDeposit request) = none := by
      rw [expiry_rows, survives]; simp [dropped]
    have after := use_none (processPreregistrationExpiry state) pq request filtered
    have noChange : eraseDeposit (processPreregistrationExpiry state) pq request =
        processPreregistrationExpiry state := by
      have keeps : ∀ row ∈
          ((processPreregistrationExpiry state).validatorPreregistrations pq).data,
          !matchesDeposit request row := by
        intro row member
        have absent := (Array.find?_eq_none.mp filtered) row member
        exact Bool.not_eq.mpr absent
      have unchanged := Array.filter_eq_self.mpr keeps
      simp only [eraseDeposit, unchanged] <;> rfl
    refine ⟨?_, fun _ => after⟩
    rw [after, before]
    by_cases matching : bindingAgrees request record <;>
      simp [matching, expiry_erase, noChange, stale]

end EthLib.Consensus
