module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.DepositPubkey
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.BuilderRequests

/-!
# Proofs: the deposits and exits of builders

These proofs state what a builder deposit and a builder exit request do to the registry of builders.

A deposit adds its amount to the sum of the builder balances, or changes nothing.

It adds the amount only when its credentials carry the builder prefix.

It then adds it when its key is known, or when its key is new and its signature is accepted.

An exit request either changes nothing, or starts the exit of one builder.

It starts the exit only when that builder is active, the address is its own and it owes nothing.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- The sum of the balances of the builders, on natural numbers. -/
def builderBalanceSum (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) : Nat :=
  ((state.builders gloas).data.toList.map (·.balance.toNat)).sum

/-- The keys of the builders, in the order of the registry. -/
def builderKeys (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    List BLSPubkey :=
  (state.builders gloas).data.toList.map (·.pubkey)

/-- The search for a key finds no builder exactly when no builder of the registry has the key. -/
theorem findBuilderByPubkey_eq_none_iff {pubkey : BLSPubkey} :
    findBuilderByPubkey state gloas pubkey = none ↔ pubkey ∉ builderKeys state gloas := by
  simp [findBuilderByPubkey, builderKeys, Array.findFinIdx?_eq_none_iff]

/-- A deposit without the builder prefix changes nothing. -/
theorem processBuilderDepositRequest_of_not_builder {request : BuilderDepositRequest}
    (other : isBuilderWithdrawalCredential request.withdrawalCredentials = false) :
    processBuilderDepositRequest config checks state gloas request = .ok state := by
  simp [processBuilderDepositRequest, other, pure, Except.pure]

/-- A new builder takes the index of a builder only if that builder may give it up.

That builder is withdrawable in the current epoch, with no balance left. -/
theorem isReusableBuilder_of_getIndexForNewBuilder_lt
    (inside : getIndexForNewBuilder state gloas < (state.builders gloas).data.size) :
    isReusableBuilder (getCurrentEpoch state)
      (state.builders gloas).data[getIndexForNewBuilder state gloas] = true := by
  unfold getIndexForNewBuilder at inside ⊢
  cases found : (state.builders gloas).data.findIdx? (isReusableBuilder (getCurrentEpoch state))
    with
  | none => simp [found] at inside
  | some index =>
    simp only [found, Option.getD_some]
    exact (Array.findIdx?_eq_some_iff_getElem.mp found).2.1

/-- The index of a new builder is at most the size of the registry. -/
theorem getIndexForNewBuilder_le_size (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) :
    getIndexForNewBuilder state gloas ≤ (state.builders gloas).data.size := by
  cases found : (state.builders gloas).data.findIdx? (isReusableBuilder (getCurrentEpoch state))
    with
  | none => simp [getIndexForNewBuilder, found]
  | some index =>
    simp only [getIndexForNewBuilder, found, Option.getD_some]
    exact Nat.le_of_lt (Array.findIdx?_eq_some_iff_getElem.mp found).1

/-- No builder before the index of a new builder may give up its index. -/
theorem isReusableBuilder_eq_false_of_lt_getIndexForNewBuilder {index : Nat}
    (earlier : index < getIndexForNewBuilder state gloas) :
    isReusableBuilder (getCurrentEpoch state)
      ((state.builders gloas).data[index]'
        (Nat.lt_of_lt_of_le earlier (getIndexForNewBuilder_le_size state gloas))) = false := by
  cases found : (state.builders gloas).data.findIdx? (isReusableBuilder (getCurrentEpoch state))
    with
  | none =>
    have inside : index < (state.builders gloas).data.size :=
      Nat.lt_of_lt_of_le earlier (getIndexForNewBuilder_le_size state gloas)
    simpa using Array.findIdx?_eq_none_iff.mp found _ (Array.getElem_mem inside)
  | some selected =>
    have before : index < selected := by
      simpa only [getIndexForNewBuilder, found, Option.getD_some] using earlier
    simpa using (Array.findIdx?_eq_some_iff_getElem.mp found).2.2 index before

/-- Replacing an element of a list of natural numbers changes the sum by the difference. -/
theorem sum_set_add {l : List Nat} {i : Nat} (inside : i < l.length) (x : Nat) :
    (l.set i x).sum + l[i] = l.sum + x := by
  induction l generalizing i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih (i := i) (by simpa using inside)
      omega

/-- Setting a builder changes the sum of balances by the difference of the two balances. -/
theorem builderBalanceSum_putBuilder {index : Nat} {builder : Builder}
    (inside : index < (state.builders gloas).data.size) :
    builderBalanceSum (state.putBuilder gloas index inside builder) gloas +
        ((state.builders gloas).data[index]).balance.toNat =
      builderBalanceSum state gloas + builder.balance.toNat := by
  unfold builderBalanceSum BeaconState.putBuilder
  simp only [Array.toList_set, List.map_set]
  have := sum_set_add (l := (state.builders gloas).data.toList.map (·.balance.toNat))
    (i := index) (by simpa using inside) builder.balance.toNat
  simpa using this

/-- From PQ the state has no PQ registrations of builders, so removing one changes nothing. -/
theorem removeBuilderPqRegistration_of_pq (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (pubkey : BLSPubkey) : removeBuilderPqRegistration state pubkey = state := by
  cases state
  unfold removeBuilderPqRegistration
  congr 1
  funext during
  exact absurd (Nat.lt_of_lt_of_le during.2 pq) (Nat.lt_irrefl _)

/-- From PQ, setting a builder after the removal of a PQ registration sets it in the state. -/
theorem putBuilder_removeBuilderPqRegistration_of_pq (pq : .pq ≤ fork)
    {pubkey : BLSPubkey} {index : Nat}
    {inside : index < ((removeBuilderPqRegistration state pubkey).builders gloas).data.size}
    {builder : Builder} :
    (removeBuilderPqRegistration state pubkey).putBuilder gloas index inside builder =
      state.putBuilder gloas index inside builder := by
  show removeBuilderPqRegistration (state.putBuilder gloas index inside builder) pubkey = _
  exact removeBuilderPqRegistration_of_pq pq _ _

/-- A builder that starts to exit keeps the sum of the builder balances. -/
theorem builderBalanceSum_initiateBuilderExit {index : BuilderIndex}
    (exited : initiateBuilderExit config state gloas index = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas := by
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
  have := builderBalanceSum_putBuilder (state := removeBuilderPqRegistration state
    ((state.builders gloas).data[index.toNat]).pubkey) (gloas := gloas)
    (builder := { (state.builders gloas).data[index.toNat] with
      withdrawableEpoch := getCurrentEpoch state + config.MIN_BUILDER_WITHDRAWABILITY_DELAY })
    inside
  exact Nat.add_right_cancel this

/-- From PQ a builder that starts to exit changes only the registry of builders. -/
theorem initiateBuilderExit_builders_of_pq (pq : .pq ≤ fork) {index : BuilderIndex}
    (exited : initiateBuilderExit config state gloas index = .ok after) :
    ∃ builders, after = { state with builders } := by
  suffices after = { state with builders := after.builders } from ⟨_, this⟩
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
  rw [putBuilder_removeBuilderPqRegistration_of_pq pq]
  rfl

/-- A builder that starts to exit keeps the size of the registry of builders. -/
theorem initiateBuilderExit_buildersSize {index : BuilderIndex}
    (exited : initiateBuilderExit config state gloas index = .ok after) :
    (after.builders gloas).data.size = (state.builders gloas).data.size := by
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
  simp [BeaconState.putBuilder]

/-- From PQ, the exit of a builder in the registry sets its withdrawable epoch, or overflows.

The epoch is the current epoch plus the delay, and it overflows at `2^64`. -/
theorem initiateBuilderExit_eq_of_pq (pq : .pq ≤ fork) {index : BuilderIndex}
    (inside : index.toNat < (state.builders gloas).data.size) :
    initiateBuilderExit config state gloas index =
      if (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
          2 ^ 64 then
        .ok (state.putBuilder gloas index.toNat inside
          { (state.builders gloas).data[index.toNat] with
            withdrawableEpoch := getCurrentEpoch state + config.MIN_BUILDER_WITHDRAWABILITY_DELAY })
      else .error (.arith .overflow) := by
  split
  · rename_i fits
    exact initiateBuilderExit_eq_ok_iff.mpr
      ⟨inside, fits, (putBuilder_removeBuilderPqRegistration_of_pq pq).symm⟩
  · rename_i overflows
    exact initiateBuilderExit_eq_error_of_overflow inside (Nat.le_of_not_lt overflows)

/-- The use of a preregistration changes only the preregistrations of builders. -/
theorem useBuilderPreregistration_eq {request : BuilderDepositRequest}
    {used : BeaconState preset fork}
    (computed : useBuilderPreregistration state request = some used) :
    ∃ preregistrations, used = { state with builderPreregistrations := preregistrations } := by
  unfold useBuilderPreregistration at computed
  split at computed
  · dsimp only at computed
    split at computed
    · split at computed
      · cases computed
        exact ⟨_, rfl⟩
      · cases computed
    · cases computed
      exact ⟨state.builderPreregistrations, rfl⟩
  · cases computed
    exact ⟨state.builderPreregistrations, rfl⟩

/-- Before PQ a deposit meets no preregistration. -/
theorem useBuilderPreregistration_of_lt_pq (early : fork < .pq)
    (request : BuilderDepositRequest) :
    useBuilderPreregistration state request = some state := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [useBuilderPreregistration, notPq, ↓reduceDIte]

/-- A deposit with the builder prefix whose preregistration is met applies to the state after it.
-/
theorem processBuilderDepositRequest_of_used {request : BuilderDepositRequest}
    {used : BeaconState preset fork}
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (computed : useBuilderPreregistration state request = some used) :
    processBuilderDepositRequest config checks state gloas request =
      applyBuilderDeposit config checks used gloas request := by
  simp only [processBuilderDepositRequest, credential, computed, Bool.true_eq_false, ↓reduceIte]

/-- A deposit with the builder prefix whose preregistration has other credentials changes nothing.
-/
theorem processBuilderDepositRequest_of_unused {request : BuilderDepositRequest}
    (computed : useBuilderPreregistration state request = none) :
    processBuilderDepositRequest config checks state gloas request = .ok state := by
  simp only [processBuilderDepositRequest, computed]
  split <;> rfl

/-- A deposit to a known key adds its amount to the sum of the builder balances. -/
theorem builderBalanceSum_applyBuilderDeposit_known {request : BuilderDepositRequest}
    {index : Fin (state.builders gloas).data.size}
    (found : findBuilderByPubkey state gloas (depositRegistryKey fork request.pubkey) = some index)
    (computed : applyBuilderDeposit config checks state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + request.amount.toNat := by
  simp only [applyBuilderDeposit, found] at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  -- Both branches end by adding the amount to the balance of the builder at the position.
  have added : ∃ balance : Gwei, balance.toNat =
      ((state.builders gloas).data[index]).balance.toNat + request.amount.toNat ∧
      ∃ builder : Builder, builder.balance = balance ∧
        after = state.putBuilder gloas index index.isLt builder := by
    split at computed
    all_goals
      obtain ⟨withdrawableEpoch, -, rest⟩ := bind_ok_iff.mp computed
      obtain ⟨balance, summed, kept⟩ := bind_ok_iff.mp rest
      rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at summed
      exact ⟨balance, summed.2, _, rfl, (Except.ok.inj kept).symm⟩
  obtain ⟨balance, summed, builder, rfl, rfl⟩ := added
  have := builderBalanceSum_putBuilder (state := state) (gloas := gloas) (builder := builder)
    index.isLt
  rw [Fin.getElem_fin] at summed
  omega

/-- Registering a builder adds its amount to the sum of the builder balances.

A reused index held a builder with no balance, so nothing else changes the sum. -/
theorem builderBalanceSum_addBuilderToRegistry {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + amount.toNat := by
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · rename_i inside
    cases computed
    have reusable := isReusableBuilder_of_getIndexForNewBuilder_lt inside
    have empty : ((state.builders gloas).data[getIndexForNewBuilder state gloas]).balance = 0 := by
      simp only [isReusableBuilder, Bool.and_eq_true, beq_iff_eq] at reusable
      exact reusable.2
    have := builderBalanceSum_putBuilder (state := state) (gloas := gloas)
      (builder := ⟨pubkey, version, executionAddress, amount, computeEpochAtSlot preset slot,
        FAR_FUTURE_EPOCH, Builder.xmssPubkeyAt fork pubkey⟩) inside
    rw [empty] at this
    simpa using this
  · cases computed
    simp [builderBalanceSum]

/-- Registering a builder keeps or grows the registry of builders by at most one.

The builder takes a reusable position or is appended. -/
theorem builders_size_addBuilderToRegistry {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size ∧
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size + 1 := by
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  all_goals
    cases computed
    simp [BeaconState.putBuilder]

/-- A deposit to a new key with an accepted signature adds its amount to the sum of the balances.

From PQ no signature is checked; the builder of a legacy deposit exits, with its balance. -/
theorem builderBalanceSum_applyBuilderDeposit_new {request : BuilderDepositRequest}
    (unknown : findBuilderByPubkey state gloas (depositRegistryKey fork request.pubkey) = none)
    (accepted : .pq ≤ fork ∨ isValidBuilderDepositSignature config checks request = .ok true)
    (computed : applyBuilderDeposit config checks state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + request.amount.toNat := by
  simp only [applyBuilderDeposit, unknown] at computed
  obtain ⟨valid, check, computed⟩ := bind_ok_iff.mp computed
  have : valid = true := by
    split at check
    · exact (Except.ok.inj check).symm
    · rcases accepted with pq | accepted
      · contradiction
      · rw [accepted] at check
        exact (Except.ok.inj check).symm
  subst this
  simp only [↓reduceIte] at computed
  obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
  rw [← builderBalanceSum_addBuilderToRegistry addedOk]
  split at computed
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    exact builderBalanceSum_initiateBuilderExit (liftAccessor_ok.mp computed)
  · cases computed
    rfl

/-- Before PQ a deposit to a new key with an invalid signature changes nothing. -/
theorem processBuilderDepositRequest_of_invalid {request : BuilderDepositRequest}
    (early : fork < .pq) (unknown : findBuilderByPubkey state gloas request.pubkey = none)
    (invalid : isValidBuilderDepositSignature config checks request = .ok false) :
    processBuilderDepositRequest config checks state gloas request = .ok state := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [processBuilderDepositRequest, useBuilderPreregistration_of_lt_pq early,
    applyBuilderDeposit, depositRegistryKey, notPq, ↓reduceIte, unknown, invalid]
  split <;> rfl

/-- An exit request changes nothing, or starts the exit of the builder with its key.

That builder is active, its address sent the request, and it owes nothing. -/
theorem processBuilderExitRequest_cases {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    after = state ∨ ∃ index,
      findBuilderByPubkey state gloas (builderExitRegistryKey fork request.pubkey) = some index ∧
      isActiveBuilder state gloas index.val.toUInt64 = .ok true ∧
      ((state.builders gloas).data[index]).executionAddress = request.sourceAddress ∧
      getPendingBalanceToWithdrawForBuilder state gloas index.val.toUInt64 = .ok 0 ∧
      initiateBuilderExit config state gloas index.val.toUInt64 = .ok after := by
  unfold processBuilderExitRequest at computed
  cases found : findBuilderByPubkey state gloas (builderExitRegistryKey fork request.pubkey) with
  | none =>
    simp only [found] at computed
    exact .inl (Except.ok.inj computed).symm
  | some index =>
    simp only [found] at computed
    obtain ⟨builderIndex, checked, computed⟩ := bind_ok_iff.mp computed
    rw [liftAccessor_ok, liftArith, mapError_ok_iff] at checked
    have small := (ofNatChecked_ok_iff.mp checked).1
    rw [ofNatChecked_of_lt small, Except.ok.injEq] at checked
    subst builderIndex
    obtain ⟨active, isActive, rest⟩ := bind_ok_iff.mp computed
    rw [liftAccessor_ok] at isActive
    split at rest
    · split at rest
      · rename_i activeTrue address
        obtain ⟨pending, isPending, rest⟩ := bind_ok_iff.mp rest
        rw [liftAccessor_ok] at isPending
        split at rest
        · rename_i zero
          subst activeTrue zero
          exact .inr ⟨index, rfl, isActive, address, isPending, liftAccessor_ok.mp rest⟩
        · exact .inl (Except.ok.inj rest).symm
      · exact .inl (Except.ok.inj rest).symm
    · exact .inl (Except.ok.inj rest).symm

/-- Registering a builder changes only the registry of builders. -/
theorem addBuilderToRegistry_builders {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    ∃ builders, after = { state with builders } := by
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  all_goals
    cases computed
    exact ⟨_, rfl⟩

/-- Registering a builder never shrinks the registry of builders. -/
theorem addBuilderToRegistry_buildersGrow {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size := by
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  all_goals
    cases computed
    simp [BeaconState.putBuilder]

/-- A deposit whose preregistration is met changes only the registry of builders. -/
theorem applyBuilderDeposit_builders {request : BuilderDepositRequest}
    (computed : applyBuilderDeposit config checks state gloas request = .ok after) :
    ∃ builders, after = { state with builders } ∧
      (state.builders gloas).data.size ≤ (builders gloas).data.size := by
  unfold applyBuilderDeposit at computed
  split at computed
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      have grows := addBuilderToRegistry_buildersGrow addedOk
      obtain ⟨_, rfl⟩ := addBuilderToRegistry_builders addedOk
      split at computed
      · rename_i legacy
        obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
        have exited := liftAccessor_ok.mp computed
        have size := initiateBuilderExit_buildersSize exited
        obtain ⟨_, rfl⟩ := initiateBuilderExit_builders_of_pq legacy.1 exited
        exact ⟨_, rfl, size ▸ grows⟩
      · cases computed
        exact ⟨_, rfl, grows⟩
    · cases computed
      exact ⟨state.builders, rfl, Nat.le_refl _⟩
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    dsimp only at computed
    split at computed
    all_goals
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact ⟨_, rfl, by simp⟩

/-- A builder deposit adds at most one builder to the registry. -/
theorem applyBuilderDeposit_builders_le {request : BuilderDepositRequest}
    (computed : applyBuilderDeposit config checks state gloas request = .ok after) :
    (after.builders gloas).data.size ≤ (state.builders gloas).data.size + 1 := by
  unfold applyBuilderDeposit at computed
  split at computed
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · -- A new key registers one builder, which may then start to exit in place.
      obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      have bound := (builders_size_addBuilderToRegistry addedOk).2
      split at computed
      · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
        have size := initiateBuilderExit_buildersSize (liftAccessor_ok.mp computed)
        omega
      · cases computed
        exact bound
    · cases computed
      exact Nat.le_succ _
  -- A known key changes its builder in place.
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    dsimp only at computed
    split at computed
    all_goals
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      simp [BeaconState.putBuilder]

/-- A successful request keeps the state, or applies the deposit once its preregistration is met. -/
theorem processBuilderDepositRequest_cases {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    after = state ∨ ∃ records, applyBuilderDeposit config checks
      { state with builderPreregistrations := records } gloas request = .ok after := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · exact .inl (Except.ok.inj computed).symm
  split at computed
  · rename_i used
    obtain ⟨records, rfl⟩ := useBuilderPreregistration_eq used
    exact .inr ⟨records, computed⟩
  · exact .inl (Except.ok.inj computed).symm

/-- A builder deposit changes only the registry and the preregistrations of builders.

The registry never shrinks. -/
theorem processBuilderDepositRequest_grows {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    ∃ builders preregistrations,
      after = { state with builders, builderPreregistrations := preregistrations } ∧
      (state.builders gloas).data.size ≤ (builders gloas).data.size := by
  rcases processBuilderDepositRequest_cases computed with rfl | ⟨records, applied⟩
  · exact ⟨_, _, rfl, Nat.le_refl _⟩
  obtain ⟨builders, rfl, grows⟩ := applyBuilderDeposit_builders applied
  exact ⟨builders, records, rfl, grows⟩

/-- A builder deposit changes only the registry and the preregistrations of builders. -/
theorem processBuilderDepositRequest_builders {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    ∃ builders preregistrations,
      after = { state with builders, builderPreregistrations := preregistrations } := by
  obtain ⟨builders, preregistrations, rfl, -⟩ := processBuilderDepositRequest_grows computed
  exact ⟨builders, preregistrations, rfl⟩

/-- A builder exit request changes only the registry and the PQ registrations of builders. -/
theorem processBuilderExitRequest_builders {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    ∃ builders registrations,
      after = { state with builders, builderPqRegistrations := registrations } := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact ⟨_, _, rfl⟩
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact ⟨_, _, rfl⟩

/-- A builder deposit keeps or grows the registry of builders by at most one.

A new key takes a reusable position or is appended, and a known key changes its builder in place.
-/
private theorem builders_size_processBuilderDepositRequest {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size ∧
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size + 1 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, rfl, grows⟩ := processBuilderDepositRequest_grows computed
    exact grows
  -- A deposit that meets its preregistration applies once, and else the state stays.
  · rcases processBuilderDepositRequest_cases computed with rfl | ⟨_, applied⟩
    · exact Nat.le_succ _
    · simpa using applyBuilderDeposit_builders_le applied

/-- A builder deposit never shrinks the registry of builders. -/
theorem processBuilderDepositRequest_buildersGrow {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size :=
  (builders_size_processBuilderDepositRequest computed).1

/-- A builder deposit adds at most one builder to the registry. -/
theorem processBuilderDepositRequest_builders_le {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    (after.builders gloas).data.size ≤ (state.builders gloas).data.size + 1 :=
  (builders_size_processBuilderDepositRequest computed).2

/-- A builder exit request keeps the number of builders. -/
theorem processBuilderExitRequest_builders_size {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    (after.builders gloas).data.size = (state.builders gloas).data.size := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · rfl
  simp only [initiateBuilderExit, bind_ok_iff] at exited
  obtain ⟨_, _, _, _, set⟩ := exited
  obtain ⟨_, rfl⟩ := setBuilder_ok set
  simp [BeaconState.putBuilder]

/-! ### The keys of the builders -/

/-- A new builder fits the layout of the fork when, from PQ, its key is in request form. -/
theorem addBuilderToRegistry_builderKeys {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after)
    (form : .pq ≤ fork → ∃ key, pubkey = requestPubkey key) (keys : BuilderKeysOfFork state) :
    BuilderKeysOfFork after := by
  -- From PQ the new builder gets the last 36 bytes of the key, so the key is their request form.
  have fits : (⟨pubkey, version, executionAddress, amount, computeEpochAtSlot preset slot,
      FAR_FUTURE_EPOCH, Builder.xmssPubkeyAt fork pubkey⟩ : Builder).KeysAt fork := by
    unfold Builder.KeysAt Builder.xmssPubkeyAt
    by_cases pq : Fork.pq ≤ fork
    · obtain ⟨key, rfl⟩ := form pq
      simp only [pq, ↓reduceIte, extract_requestPubkey]
    · simp [pq]
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · cases computed
    exact keys.putBuilder _ fits
  · cases computed
    intro gloas' other member
    rcases Array.mem_push.mp member with old | rfl
    · exact keys gloas' other old
    · exact fits

/-- A deposit whose preregistration is met keeps every builder fitting the layout. -/
theorem applyBuilderDeposit_builderKeys {request : BuilderDepositRequest}
    (computed : applyBuilderDeposit config checks state gloas request = .ok after)
    (keys : BuilderKeysOfFork state) : BuilderKeysOfFork after := by
  unfold applyBuilderDeposit at computed
  split at computed
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      -- From PQ the deposit names its builder by the request form of a leanXMSS key.
      have keysAdded := addBuilderToRegistry_builderKeys addedOk
        (fun pq => ⟨computeDepositPubkey request.pubkey.bytes, by simp [depositRegistryKey, pq]⟩)
        keys
      split at computed
      · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
        exact keysAdded.initiateBuilderExit (liftAccessor_ok.mp computed)
      · cases computed
        exact keysAdded
    · cases computed
      exact keys
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    dsimp only at computed
    split at computed
    all_goals
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact keys.putBuilder _ (keys.getElem gloas _)

/-- A builder deposit keeps every builder fitting the layout of the fork. -/
theorem processBuilderDepositRequest_builderKeys {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after)
    (keys : BuilderKeysOfFork state) : BuilderKeysOfFork after := by
  rcases processBuilderDepositRequest_cases computed with rfl | ⟨_, applied⟩
  · exact keys
  exact applyBuilderDeposit_builderKeys applied keys

/-- A builder exit request keeps every builder fitting the layout of the fork. -/
theorem processBuilderExitRequest_builderKeys {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after)
    (keys : BuilderKeysOfFork state) : BuilderKeysOfFork after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact keys
  · exact keys.initiateBuilderExit exited

/-- A builder exit request never shrinks the registry of builders. -/
theorem processBuilderExitRequest_buildersGrow {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size :=
  Nat.le_of_eq (processBuilderExitRequest_builders_size computed).symm

/-- Registering a builder rejects its chosen position when it is at least `2^64`. -/
theorem addBuilderToRegistry_error_of_le {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (large : 2 ^ 64 ≤ getIndexForNewBuilder state gloas) :
    addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .error (.accessor (.arith .overflow)) := by
  simp [addBuilderToRegistry, liftAccessor, liftArith, ofNatChecked, ofNat?,
    Nat.not_lt.mpr large, Except.mapError, bind, Except.bind]

/-- Registering a builder succeeds exactly when the index of a new builder is below `2^64`. -/
theorem addBuilderToRegistry_ok_iff {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot} :
    (∃ after, addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) ↔ getIndexForNewBuilder state gloas < 2 ^ 64 := by
  constructor
  · rintro ⟨_, computed⟩
    refine Nat.lt_of_not_le fun large => ?_
    rw [addBuilderToRegistry_error_of_le large] at computed
    cases computed
  · intro small
    simp only [addBuilderToRegistry, liftAccessor, liftArith, ofNatChecked_of_lt small,
      Except.mapError, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩

/-- Registering a builder puts it at the index of a new builder, or appends it to the registry. -/
theorem addBuilderToRegistry_registry {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    let builders := (state.builders gloas).data
    let index := getIndexForNewBuilder state gloas
    let builder : Builder := ⟨pubkey, version, executionAddress, amount,
      computeEpochAtSlot preset slot, FAR_FUTURE_EPOCH, Builder.xmssPubkeyAt fork pubkey⟩
    (after.builders gloas).data =
      if inside : index < builders.size then builders.set index builder inside
      else builders.push builder := by
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  dsimp only
  split at computed
  · rename_i inside
    cases computed
    simp only [inside, ↓reduceDIte]
    rfl
  · rename_i outside
    cases computed
    simp only [outside, ↓reduceDIte]

/-- A deposit whose preregistration is met rejects a matching position of `2^64` or more. -/
theorem applyBuilderDeposit_error_of_le {request : BuilderDepositRequest}
    {position : Fin (state.builders gloas).data.size}
    (found : findBuilderByPubkey state gloas (depositRegistryKey fork request.pubkey) =
      some position)
    (large : 2 ^ 64 ≤ position.val) :
    applyBuilderDeposit config checks state gloas request =
      .error (.accessor (.arith .overflow)) := by
  simp [applyBuilderDeposit, found, liftAccessor, liftArith, ofNatChecked,
    ofNat?, Nat.not_lt.mpr large, Except.mapError, bind, Except.bind]

/-- A builder exit rejects a matching position of `2^64` or more before testing its activity. -/
theorem processBuilderExitRequest_error_of_le {request : BuilderExitRequest}
    {position : Fin (state.builders gloas).data.size}
    (found : findBuilderByPubkey state gloas (builderExitRegistryKey fork request.pubkey) =
      some position)
    (large : 2 ^ 64 ≤ position.val) :
    processBuilderExitRequest config state gloas request =
      .error (.accessor (.arith .overflow)) := by
  simp [processBuilderExitRequest, found, liftAccessor, liftArith, ofNatChecked,
    ofNat?, Nat.not_lt.mpr large, Except.mapError, bind, Except.bind]

/-- A builder deposit changes only the registry and the preregistrations of builders. -/
theorem processBuilderDepositRequest_eq {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    ∃ builders preregistrations,
      after = { state with builders := builders, builderPreregistrations := preregistrations } :=
  processBuilderDepositRequest_builders computed

/-- From PQ, the exit of a new builder at a reused index, or the overflow of its epoch. -/
private theorem initiateBuilderExit_newBuilder_reuse {index : Nat} {builder : Builder}
    (inside : index < (state.builders gloas).data.size)
    (small : index < 2 ^ 64) (pq : .pq ≤ fork) :
    liftAccessor (initiateBuilderExit config (state.putBuilder gloas index inside builder)
        gloas index.toUInt64) =
      if (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
          2 ^ 64 then
        .ok (state.putBuilder gloas index inside { builder with
          withdrawableEpoch := getCurrentEpoch state + config.MIN_BUILDER_WITHDRAWABILITY_DELAY })
      else .error (.accessor (.arith .overflow)) := by
  have indexNat := toNat_toUInt64 small
  have inAdded : index.toUInt64.toNat <
      ((state.putBuilder gloas index inside builder).builders gloas).data.size := by
    simpa [indexNat, BeaconState.putBuilder] using inside
  have epoch : getCurrentEpoch (state.putBuilder gloas index inside builder) =
      getCurrentEpoch state := rfl
  rw [initiateBuilderExit_eq_of_pq pq inAdded, epoch]
  by_cases fits : (getCurrentEpoch state).toNat +
      config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
  <;> simp [fits, liftAccessor, Except.mapError, BeaconState.putBuilder, indexNat]

/-- From PQ, the exit of a new builder at the end of the registry, or the overflow of its epoch. -/
private theorem initiateBuilderExit_newBuilder_append {builder : Builder}
    (small : (state.builders gloas).data.size < 2 ^ 64) (pq : .pq ≤ fork) :
    let registry := (state.builders gloas).data
    let added : BeaconState preset fork := { state with
      builders := fun _ => ⟨registry.push builder⟩ }
    liftAccessor (initiateBuilderExit config added gloas registry.size.toUInt64) =
      if (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
          2 ^ 64 then
        .ok { state with builders := fun _ => ⟨registry.push { builder with
          withdrawableEpoch := getCurrentEpoch state + config.MIN_BUILDER_WITHDRAWABILITY_DELAY
          }⟩ }
      else .error (.accessor (.arith .overflow)) := by
  dsimp only
  have indexNat := toNat_toUInt64 small
  have inAdded : (state.builders gloas).data.size.toUInt64.toNat <
      (({ state with builders := fun _ => ⟨(state.builders gloas).data.push builder⟩ } :
        BeaconState preset fork).builders gloas).data.size := by
    simp [indexNat]
  have epoch : getCurrentEpoch ({ state with
      builders := fun _ => ⟨(state.builders gloas).data.push builder⟩ } :
        BeaconState preset fork) = getCurrentEpoch state := rfl
  rw [initiateBuilderExit_eq_of_pq pq inAdded, epoch]
  by_cases fits : (getCurrentEpoch state).toNat +
      config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
  <;> simp [fits, liftAccessor, Except.mapError, BeaconState.putBuilder, indexNat, Array.set_push]

/-- A builder deposit, written out with each of its checks in the order that it makes them.

Without the builder prefix, or with credentials its preregistration rejects, nothing changes.

A new key with an accepted signature adds a builder; from PQ, one with a legacy key starts to exit.

A known key tops up its builder, and an exited builder with a balance of 0 gets a new epoch.

An index, an epoch or a balance that does not fit in 64 bits is an overflow. -/
theorem processBuilderDepositRequest_spec {request : BuilderDepositRequest} :
    processBuilderDepositRequest config checks state gloas request =
      if isBuilderWithdrawalCredential request.withdrawalCredentials = false then .ok state
      else match useBuilderPreregistration state request with
      | none => .ok state
      | some base =>
        let key := depositRegistryKey fork request.pubkey
        let registry := (base.builders gloas).data
        let epoch := getCurrentEpoch base
        let delay := config.MIN_BUILDER_WITHDRAWABILITY_DELAY
        let epochFits := epoch.toNat + delay.toNat < 2 ^ 64
        let overflow : TransitionError := .accessor (.arith .overflow)
        match findBuilderByPubkey base gloas key with
        | none =>
          match (if .pq ≤ fork then .ok true
            else isValidBuilderDepositSignature config checks request) with
          | .error error => .error error
          | .ok false => .ok base
          | .ok true =>
            let index := getIndexForNewBuilder base gloas
            -- From PQ, a legacy key starts the exit of its new builder at once.
            let legacy := .pq ≤ fork ∧ isLegacyPubkey request.pubkey.bytes = true
            if index < 2 ^ 64 then
              if legacy ∧ ¬ epochFits then .error overflow
              else
                let builder : Builder :=
                  ⟨key, PAYLOAD_BUILDER_VERSION, credentialAddress request.withdrawalCredentials,
                    request.amount, computeEpochAtSlot preset base.slot,
                    if legacy then epoch + delay else FAR_FUTURE_EPOCH,
                    Builder.xmssPubkeyAt fork key⟩
                -- A reused index takes the new builder in place, and else it goes at the end.
                if inside : index < registry.size then
                  .ok (base.putBuilder gloas index inside builder)
                else .ok { base with builders := fun _ => ⟨registry.push builder⟩ }
            else .error overflow
        | some index =>
          let builder := registry[index]
          -- An exited builder with a balance of 0 gets a new withdrawable epoch.
          let reset := builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH ∧ builder.balance = 0
          if index.val < 2 ^ 64 then
            if reset ∧ ¬ epochFits then .error overflow
            else if builder.balance.toNat + request.amount.toNat < 2 ^ 64 then
              .ok (base.putBuilder gloas index.val index.isLt { builder with
                withdrawableEpoch := if reset then epoch + delay else builder.withdrawableEpoch
                balance := builder.balance + request.amount })
            else .error overflow
          else .error overflow := by
  cases credential : isBuilderWithdrawalCredential request.withdrawalCredentials
  · exact processBuilderDepositRequest_of_not_builder credential
  simp only [Bool.true_eq_false, ↓reduceIte]
  cases used : useBuilderPreregistration state request with
  | none => exact processBuilderDepositRequest_of_unused used
  | some base =>
    rw [processBuilderDepositRequest_of_used credential used]
    dsimp only
    cases found : findBuilderByPubkey base gloas (depositRegistryKey fork request.pubkey) with
    | none =>
      simp only [applyBuilderDeposit, found, pure, Except.pure]
      cases signature : (if .pq ≤ fork then .ok true
          else isValidBuilderDepositSignature config checks request) with
      | error error => rfl
      | ok accepted =>
        cases accepted
        · rfl
        simp only [bind, Except.bind, ↓reduceIte]
        by_cases small : getIndexForNewBuilder base gloas < 2 ^ 64
        · have checked :
              liftAccessor (liftArith (ofNatChecked (getIndexForNewBuilder base gloas))) =
                .ok (getIndexForNewBuilder base gloas).toUInt64 := by
            simp only [ofNatChecked_of_lt small, liftAccessor, liftArith, Except.mapError]
          simp only [small, ↓reduceIte, addBuilderToRegistry, checked, bind, Except.bind]
          by_cases inside : getIndexForNewBuilder base gloas < (base.builders gloas).data.size
          <;> by_cases legacy : .pq ≤ fork ∧ isLegacyPubkey request.pubkey.bytes = true
          · simp only [inside, ↓reduceDIte, pure, Except.pure, legacy, ↓reduceIte, true_and]
            rw [initiateBuilderExit_newBuilder_reuse inside small legacy.1]
            by_cases fits : (getCurrentEpoch base).toNat +
                config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
            <;> simp only [fits, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          · simp only [inside, ↓reduceDIte, pure, Except.pure, legacy, ↓reduceIte, false_and]
          · have atEnd : getIndexForNewBuilder base gloas = (base.builders gloas).data.size :=
              Nat.le_antisymm (getIndexForNewBuilder_le_size base gloas) (Nat.le_of_not_lt inside)
            simp only [inside, ↓reduceDIte, pure, Except.pure, legacy, ↓reduceIte, true_and]
            have sizeSmall : (base.builders gloas).data.size < 2 ^ 64 := atEnd ▸ small
            rw [atEnd, initiateBuilderExit_newBuilder_append sizeSmall legacy.1]
            by_cases fits : (getCurrentEpoch base).toNat +
                config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
            <;> simp only [fits, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          · simp only [inside, ↓reduceDIte, pure, Except.pure, legacy, ↓reduceIte, false_and]
        · rw [addBuilderToRegistry_error_of_le (Nat.le_of_not_lt small)]
          simp only [small, ↓reduceIte]
    | some index =>
      by_cases small : index.val < 2 ^ 64
      · simp only [applyBuilderDeposit, found, ofNatChecked_of_lt small, liftAccessor, liftArith,
          Except.mapError, bind, Except.bind, small, ↓reduceIte, Fin.getElem_fin]
        by_cases hw :
            ((base.builders gloas).data[index.val]'index.isLt).withdrawableEpoch ≠
              FAR_FUTURE_EPOCH
        <;> by_cases hb : ((base.builders gloas).data[index.val]'index.isLt).balance = 0
        <;> by_cases fits : (getCurrentEpoch base).toNat +
          config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
        <;> by_cases balance :
          ((base.builders gloas).data[index.val]'index.isLt).balance.toNat +
            request.amount.toNat < 2 ^ 64
        <;> simp [hw, hb, fits, balance, addChecked, pure, Except.pure, request.amount.toNat_lt]
      · rw [applyBuilderDeposit_error_of_le found (Nat.le_of_not_lt small)]
        simp only [small, ↓reduceIte]

end EthLib.Consensus
