module

public import EthLib.Consensus.Proofs.DepositPubkey
public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: the keys that requests name from PQ

From PQ the registry holds each key in its request form: 12 zero bytes, then the leanXMSS key.

A request then finds a validator by its 48 bytes, with no step for a legacy key.

These proofs show that this lookup is the one of the PQ rules.

A legacy key, whose first 12 bytes are not all zero, finds no validator.

Any other key finds the first validator whose leanXMSS key is its last 36 bytes.

A key in request form finds the first validator with that leanXMSS key.

A withdrawal request with a legacy key therefore changes nothing.

The early return of the rules says so.

So does a consolidation request with a legacy key, when it succeeds.

EthLib reads the consolidation churn before the keys, so an error there comes first.

A builder exit reads only the last 36 bytes of its key, legacy or not.

It finds the first builder whose leanXMSS key they are, when each builder key is in request form.

Two exits whose keys differ only in their first 12 bytes thus change the state alike.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- The request form of a leanXMSS key is not a legacy key. -/
theorem isLegacyPubkey_requestPubkey (key : XMSSPubkey) :
    isLegacyPubkey (requestPubkey key).bytes = false := by
  have prefixed : (requestPubkey key).bytes.extract 0 12 = XMSS_DEPOSIT_PREFIX := by
    ext i lt
    have low : i < 12 := by simp at lt; omega
    simp only [requestPubkey, Vector.getElem_extract, Nat.zero_add]
    rw [Vector.getElem_append]
    simp only [low, ↓reduceDIte]
  simp [isLegacyPubkey, prefixed]

/-- A key that is not legacy is the request form of the leanXMSS key that it names. -/
theorem requestPubkey_computeDepositPubkey {key : BLSPubkey}
    (fresh : isLegacyPubkey key.bytes = false) :
    requestPubkey (computeDepositPubkey key.bytes) = key := by
  have prefixed : key.bytes.extract 0 12 = XMSS_DEPOSIT_PREFIX := by
    simpa [isLegacyPubkey] using fresh
  obtain ⟨bytes⟩ := key
  simp only [computeDepositPubkey, fresh, Bool.false_eq_true, ↓reduceIte, requestPubkey,
    BLSPubkey.mk.injEq]
  ext i lt
  rw [Vector.getElem_append]
  by_cases low : i < 12
  · have same := congrArg (·[i]'low) prefixed
    simp only [Vector.getElem_extract, Nat.zero_add] at same
    simp only [low, ↓reduceDIte, ← same]
  · simp only [low, ↓reduceDIte, Vector.getElem_extract]
    congr 1
    omega

/-- Two predicates that agree on the members of an array find the same first position. -/
private theorem findFinIdx?_congr_mem {α : Type} {xs : Array α} {p q : α → Bool}
    (agree : ∀ x ∈ xs, p x = q x) : xs.findFinIdx? p = xs.findFinIdx? q := by
  cases found : xs.findFinIdx? q with
  | none =>
    rw [Array.findFinIdx?_eq_none_iff] at found ⊢
    intro x member
    rw [agree x member]
    exact found x member
  | some i =>
    rw [Array.findFinIdx?_eq_some_iff] at found ⊢
    refine ⟨by rw [agree xs[i] (Array.getElem_mem _)]; exact found.1, fun j before => ?_⟩
    rw [agree xs[j] (Array.getElem_mem _)]
    exact found.2 j before

/-- The leanXMSS key that a key which is not legacy names: its last 36 bytes. -/
theorem computeDepositPubkey_of_not_legacy {key : Vector UInt8 48}
    (fresh : isLegacyPubkey key = false) : computeDepositPubkey key = ⟨key.extract 12 48⟩ := by
  simp [computeDepositPubkey, fresh]

/-- A request key matches a key of request form exactly when it names that leanXMSS key.

A legacy request key matches none. -/
theorem requestPubkey_beq_iff (key : XMSSPubkey) (request : BLSPubkey) :
    (requestPubkey key == request) =
      (!isLegacyPubkey request.bytes && key == computeDepositPubkey request.bytes) := by
  cases legacy : isLegacyPubkey request.bytes
  · simp only [Bool.not_false, Bool.true_and]
    by_cases same : key = computeDepositPubkey request.bytes
    · subst same
      simp [requestPubkey_computeDepositPubkey legacy]
    · have differ : requestPubkey key ≠ request := fun hit =>
        same (requestPubkey_injective (hit.trans (requestPubkey_computeDepositPubkey legacy).symm))
      rw [beq_eq_false_iff_ne.mpr differ, beq_eq_false_iff_ne.mpr same]
  · have differ : requestPubkey key ≠ request := fun hit => by
      have := isLegacyPubkey_requestPubkey key
      rw [hit, legacy] at this
      exact Bool.noConfusion this
    simp [differ]

/-- From PQ, a legacy key is the key of no validator, when every key is in request form. -/
theorem findValidatorByPubkey_of_legacy (pq : .pq ≤ fork)
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork) {key : BLSPubkey}
    (legacy : isLegacyPubkey key.bytes = true) : findValidatorByPubkey state key = none := by
  rw [findValidatorByPubkey, Array.findFinIdx?_eq_none_iff]
  intro validator member
  have form : validator.pubkey = requestPubkey validator.xmssPubkey := by
    simpa [Validator.KeysAt, pq] using keys validator member
  rw [form, requestPubkey_beq_iff, legacy]
  simp

/-- From PQ, any other key finds the first validator whose leanXMSS key is its last 36 bytes. -/
theorem findValidatorByPubkey_of_not_legacy (pq : .pq ≤ fork)
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork) {key : BLSPubkey}
    (fresh : isLegacyPubkey key.bytes = false) :
    findValidatorByPubkey state key =
      state.validators.data.findFinIdx? (·.xmssPubkey == ⟨key.bytes.extract 12 48⟩) := by
  unfold findValidatorByPubkey
  refine findFinIdx?_congr_mem fun validator member => ?_
  have form : validator.pubkey = requestPubkey validator.xmssPubkey := by
    simpa [Validator.KeysAt, pq] using keys validator member
  rw [form, requestPubkey_beq_iff, fresh, computeDepositPubkey_of_not_legacy fresh]
  rfl

/-- From PQ, a key in request form finds the first validator with that leanXMSS key. -/
theorem findValidatorByPubkey_requestPubkey (pq : .pq ≤ fork)
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork) (key : XMSSPubkey) :
    findValidatorByPubkey state (requestPubkey key) =
      state.validators.data.findFinIdx? (·.xmssPubkey == key) := by
  unfold findValidatorByPubkey
  refine findFinIdx?_congr_mem fun validator member => ?_
  have form : validator.pubkey = requestPubkey validator.xmssPubkey := by
    simpa [Validator.KeysAt, pq] using keys validator member
  rw [form, requestPubkey_beq_iff, isLegacyPubkey_requestPubkey]
  simp only [Bool.not_false, Bool.true_and]
  exact congrArg (validator.xmssPubkey == ·) (computeDepositPubkey_prefixed key)

/-- From PQ, a builder exit names the request form of the last 36 bytes of its key. -/
theorem builderExitRegistryKey_of_pq (pq : .pq ≤ fork) (key : BLSPubkey) :
    builderExitRegistryKey fork key = requestPubkey ⟨key.bytes.extract 12 48⟩ := by
  simp [builderExitRegistryKey, pq]

/-- From PQ, an exit finds the first builder whose leanXMSS key is the last 36 bytes of its key.

Every builder key must be in request form. -/
theorem findBuilderByPubkey_builderExitRegistryKey (pq : .pq ≤ fork) {gloas : .glamsterdam ≤ fork}
    (keys : BuilderKeysOfFork state) (key : BLSPubkey) :
    findBuilderByPubkey state gloas (builderExitRegistryKey fork key) =
      (state.builders gloas).data.findFinIdx? (·.xmssPubkey == ⟨key.bytes.extract 12 48⟩) := by
  unfold findBuilderByPubkey
  rw [builderExitRegistryKey_of_pq pq]
  refine findFinIdx?_congr_mem fun builder member => ?_
  have form : builder.pubkey = requestPubkey builder.xmssPubkey := by
    simpa [Builder.KeysAt, pq] using keys gloas builder member
  rw [form]
  -- The request form is injective, so two request forms match exactly when their keys do.
  by_cases same : builder.xmssPubkey = ⟨key.bytes.extract 12 48⟩
  · simp [same]
  · rw [beq_eq_false_iff_ne.mpr (fun hit => same (requestPubkey_injective hit)),
      beq_eq_false_iff_ne.mpr same]

/-- From PQ, two builder exits whose keys share their last 36 bytes change the state alike.

They must come from the same address; the first 12 bytes of each key may differ, legacy or not. -/
theorem processBuilderExitRequest_of_suffix (pq : .pq ≤ fork) {config : Config}
    {gloas : .glamsterdam ≤ fork} {request other : BuilderExitRequest}
    (suffix : request.pubkey.bytes.extract 12 48 = other.pubkey.bytes.extract 12 48)
    (source : request.sourceAddress = other.sourceAddress) :
    processBuilderExitRequest config state gloas request =
      processBuilderExitRequest config state gloas other := by
  have named : builderExitRegistryKey fork request.pubkey =
      builderExitRegistryKey fork other.pubkey := by
    rw [builderExitRegistryKey_of_pq pq, builderExitRegistryKey_of_pq pq, suffix]
  unfold processBuilderExitRequest
  rw [named, source]

/-- From PQ, a withdrawal request with a legacy key changes nothing.

Every key of the registry is in request form. -/
theorem processWithdrawalRequest_of_legacy (pq : .pq ≤ fork)
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork) {config : Config}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (legacy : isLegacyPubkey request.validatorPubkey.bytes = true) :
    processWithdrawalRequest config state electra request = .ok state := by
  unfold processWithdrawalRequest
  simp only [findValidatorByPubkey_of_legacy pq keys legacy]
  split <;> rfl

/-- From PQ, a consolidation request with a legacy key changes nothing, when it succeeds.

Every key of the registry is in request form; one legacy key of the two is enough. -/
theorem processConsolidationRequest_of_legacy (pq : .pq ≤ fork)
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork) {config : Config}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest} {after : BeaconState preset fork}
    (legacy : isLegacyPubkey request.sourcePubkey.bytes = true ∨
      isLegacyPubkey request.targetPubkey.bytes = true)
    (computed : processConsolidationRequest config state electra request = .ok after) :
    after = state := by
  unfold processConsolidationRequest at computed
  split at computed
  -- With one key for both, the source key is legacy too.
  · rename_i same
    have source : isLegacyPubkey request.sourcePubkey.bytes = true := by
      rcases legacy with legacy | legacy
      · exact legacy
      · rwa [beq_iff_eq.mp same]
    simp only [findValidatorByPubkey_of_legacy pq keys source] at computed
    cases computed
    rfl
  · simp only [bind, Except.bind, pure, Except.pure] at computed
    rcases legacy with legacy | legacy
    all_goals simp only [findValidatorByPubkey_of_legacy pq keys legacy] at computed
    all_goals repeat' split at computed
    all_goals first
      | (cases computed; rfl)
      | (cases computed; done)

end EthLib.Consensus
