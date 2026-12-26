module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.BuilderRequests

/-!
# Proofs: the deposits and exits of builders

These proofs state what a builder deposit and a builder exit request do to the registry of builders.

A deposit adds its amount to the sum of the builder balances, or changes nothing.

It adds the amount only when its credentials carry the builder prefix.

It then adds it when its key is known, or when its key is new and its signature is valid.

A deposit to a known key also gives a swept builder a withdrawable epoch after the delay.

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

/-- A deposit to a known key adds its amount to the sum of the builder balances. -/
theorem builderBalanceSum_processBuilderDepositRequest_known {request : BuilderDepositRequest}
    {index : Fin (state.builders gloas).data.size}
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (found : findBuilderByPubkey state gloas request.pubkey = some index)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + request.amount.toNat := by
  simp only [processBuilderDepositRequest, credential, found, Bool.true_eq_false,
    ↓reduceIte] at computed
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

/-- A deposit with the builder prefix to a known key adds its amount to that builder only.

A swept builder, one that has exited with no balance, gets a new withdrawable epoch. -/
theorem processBuilderDepositRequest_known_eq {request : BuilderDepositRequest}
    {index : Fin (state.builders gloas).data.size}
    -- The credentials carry the builder prefix.
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    -- The key of the deposit is the key of the builder at the index.
    (found : findBuilderByPubkey state gloas request.pubkey = some index)
    -- The deposit succeeds.
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    -- Only the builder at the index changes.
    --
    -- The sums cannot wrap: a deposit that succeeds has no overflow.
    after = state.putBuilder gloas index index.isLt
      { (state.builders gloas).data[index] with
        -- A swept builder is withdrawable after the delay, and any other keeps its epoch.
        withdrawableEpoch :=
          if (state.builders gloas).data[index].withdrawableEpoch ≠ FAR_FUTURE_EPOCH ∧
              (state.builders gloas).data[index].balance = 0 then
            getCurrentEpoch state + config.MIN_BUILDER_WITHDRAWABILITY_DELAY
          else (state.builders gloas).data[index].withdrawableEpoch
        -- The balance grows by the amount.
        balance := (state.builders gloas).data[index].balance + request.amount } := by
  simp only [processBuilderDepositRequest, credential, found, Bool.true_eq_false,
    ↓reduceIte] at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  have fits : ∀ {a b c : UInt64}, a.toNat + b.toNat < 2 ^ 64 → c.toNat = a.toNat + b.toNat →
      c = a + b := fun fits value =>
    UInt64.toNat_inj.mp (by rw [value, Uint64.toNat_add_of_lt fits])
  split at computed
  all_goals
    rename_i swept
    obtain ⟨withdrawableEpoch, epoch, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨balance, summed, kept⟩ := bind_ok_iff.mp rest
    rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at summed
    rw [← Except.ok.inj kept, fits summed.1 summed.2]
  · rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at epoch
    rw [fits epoch.1 epoch.2]
    split
    · rfl
    · exact absurd swept ‹_›
  · rw [← Except.ok.inj epoch]
    split
    · exact absurd ‹_› swept
    · rfl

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
        FAR_FUTURE_EPOCH⟩) inside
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

/-- A deposit to a new key with a valid signature adds its amount to the sum of the balances. -/
theorem builderBalanceSum_processBuilderDepositRequest_new {request : BuilderDepositRequest}
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (unknown : findBuilderByPubkey state gloas request.pubkey = none)
    (valid : isValidBuilderDepositSignature config checks request = .ok true)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas + request.amount.toNat := by
  simp only [processBuilderDepositRequest, credential, unknown, valid, Bool.true_eq_false,
    ↓reduceIte, bind, Except.bind] at computed
  exact builderBalanceSum_addBuilderToRegistry computed

/-- A deposit to a new key with an invalid signature changes nothing. -/
theorem processBuilderDepositRequest_of_invalid {request : BuilderDepositRequest}
    (unknown : findBuilderByPubkey state gloas request.pubkey = none)
    (invalid : isValidBuilderDepositSignature config checks request = .ok false) :
    processBuilderDepositRequest config checks state gloas request = .ok state := by
  simp only [processBuilderDepositRequest, unknown, invalid]
  split <;> rfl

/-- An exit request changes nothing, or starts the exit of the builder with its key.

That builder is active, its address sent the request, and it owes nothing. -/
theorem processBuilderExitRequest_cases {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    after = state ∨ ∃ index, findBuilderByPubkey state gloas request.pubkey = some index ∧
      isActiveBuilder state gloas index.val.toUInt64 = .ok true ∧
      ((state.builders gloas).data[index]).executionAddress = request.sourceAddress ∧
      getPendingBalanceToWithdrawForBuilder state gloas index.val.toUInt64 = .ok 0 ∧
      initiateBuilderExit config state gloas index.val.toUInt64 = .ok after := by
  unfold processBuilderExitRequest at computed
  cases found : findBuilderByPubkey state gloas request.pubkey with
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

/-- A builder deposit changes only the registry of builders. -/
theorem processBuilderDepositRequest_builders {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    ∃ builders, after = { state with builders } := by
  unfold processBuilderDepositRequest addBuilderToRegistry at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first | (cases computed; done) | (cases computed; exact ⟨_, rfl⟩)

/-- A builder exit request changes only the registry of builders. -/
theorem processBuilderExitRequest_builders {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    ∃ builders, after = { state with builders } := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact ⟨_, rfl⟩
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact ⟨_, rfl⟩

/-- A builder deposit keeps or grows the registry of builders by at most one.

A new key takes a reusable position or is appended, and a known key changes its builder in place.
-/
private theorem builders_size_processBuilderDepositRequest {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size ∧
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size + 1 := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ ⟨Nat.le_refl _, Nat.le_succ _⟩
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · exact builders_size_addBuilderToRegistry computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact computed ▸ ⟨Nat.le_refl _, Nat.le_succ _⟩
  · dsimp only at computed
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    split at computed
    all_goals
      obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
      cases computed
      simp [BeaconState.putBuilder]

/-- A builder deposit never shrinks the registry of builders. -/
theorem processBuilderDepositRequest_buildersGrow {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size :=
  (builders_size_processBuilderDepositRequest computed).1

/-- The registration of a builder: all of it but its balance and its withdrawable epoch. -/
def Builder.registration (builder : Builder) : Builder :=
  { builder with balance := 0, withdrawableEpoch := 0 }

/-- The checks and the registry position of a deposit that replaces a builder. -/
structure ReplacesBuilder (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (request : BuilderDepositRequest) (n : Nat) : Prop where
  /-- The credentials carry the builder prefix. -/
  credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true
  /-- The registry lacks the key just before the request. -/
  fresh : findBuilderByPubkey state gloas request.pubkey = none
  /-- The signature check accepts this request under the builder deposit domain. -/
  accepted : isValidBuilderDepositSignature config checks request = .ok true
  /-- The search for a reusable position selects this index. -/
  selected : getIndexForNewBuilder state gloas = n
  /-- The position already holds a builder. -/
  inside : n < (state.builders gloas).data.size

/-- A change of registration at an existing position can only come from a new key. -/
private theorem replacesBuilder_of_processBuilderDepositRequest
    {request : BuilderDepositRequest} {n : Nat} {new : Builder}
    -- The request succeeds.
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after)
    -- The position already held a builder.
    (inside : n < (state.builders gloas).data.size)
    -- The old registration differs from that of `new`.
    (changed : (state.builders gloas).data[n]?.map Builder.registration ≠ some new.registration)
    -- The new registration is present after processing the deposit.
    (found : (after.builders gloas).data[n]?.map Builder.registration = some new.registration) :
    -- The request replaces the builder here.
    ReplacesBuilder config checks state gloas request n ∧
      -- It supplies the key and the payout address.
      new.pubkey = request.pubkey ∧
      new.executionAddress = credentialAddress request.withdrawalCredentials := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact absurd found changed
  rename_i credential
  split at computed
  · rename_i fresh
    obtain ⟨accepted, checked, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · rename_i valid
      subst valid
      simp only [addBuilderToRegistry, bind_ok_iff] at computed
      obtain ⟨_, -, computed⟩ := computed
      split at computed
      · rename_i reused
        cases computed
        simp only [BeaconState.putBuilder, Array.getElem?_set reused] at found
        split at found
        · rename_i here
          simp only [Option.map_some, Option.some.injEq, Builder.registration,
            Builder.mk.injEq] at found
          exact ⟨⟨Bool.eq_true_of_ne_false credential, fresh, checked, here, inside⟩,
            found.1.symm, found.2.2.1.symm⟩
        · exact absurd found changed
      · -- An append leaves every existing position alone.
        cases computed
        simp only [Array.getElem?_push, Nat.ne_of_lt inside, ↓reduceIte] at found
        exact absurd found changed
    · cases computed
      exact absurd found changed
  · -- A top-up changes only the balance and possibly the withdrawable epoch.
    rename_i index _
    dsimp only at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    all_goals
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      refine False.elim <| changed ?_
      simp only [BeaconState.putBuilder, Array.getElem?_set index.isLt] at found
      split at found
      · rename_i here
        subst n
        rw [Array.getElem?_eq_getElem index.isLt]
        exact found
      · exact found

/-- A changed registration comes from a request at a position in the original deposit list. -/
theorem replacesBuilder_of_foldlM_processBuilderDepositRequest
    {requests : List BuilderDepositRequest} {n : Nat} {new : Builder}
    -- All deposits succeed, including any that the transition ignores.
    (computed : requests.foldlM (processBuilderDepositRequest config checks · gloas ·) state =
      .ok after)
    -- The position already existed.
    (inside : n < (state.builders gloas).data.size)
    -- The previous registration differs from the one after the deposits.
    (changed : (state.builders gloas).data[n]?.map Builder.registration ≠ some new.registration)
    -- The final registration is that of `new`.
    (found : (after.builders gloas).data[n]?.map Builder.registration = some new.registration) :
    -- The deposit at position `i` runs after exactly the first `i` deposits.
    ∃ i request before next, requests[i]? = some request ∧
      (requests.take i).foldlM (processBuilderDepositRequest config checks · gloas ·) state =
        .ok before ∧
      -- The request succeeds and takes the registry position `n`.
      processBuilderDepositRequest config checks before gloas request = .ok next ∧
      ReplacesBuilder config checks before gloas request n ∧
      -- The final builder has this request's key and payout address.
      new.pubkey = request.pubkey ∧
      new.executionAddress = credentialAddress request.withdrawalCredentials := by
  induction requests generalizing state with
  | nil =>
    cases computed
    exact absurd found changed
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, tail⟩ := computed
    by_cases same : (middle.builders gloas).data[n]?.map Builder.registration =
        some new.registration
    · exact ⟨0, request, state, middle, rfl, rfl, first,
        replacesBuilder_of_processBuilderDepositRequest first inside changed same⟩
    -- Keep the original offset even when the first request did nothing.
    have grown := processBuilderDepositRequest_buildersGrow first
    obtain ⟨i, req, before, next, read, earlier, step⟩ :=
      ih tail (Nat.lt_of_lt_of_le inside grown) same
    refine ⟨i + 1, req, before, next, read, ?_, step⟩
    rw [List.take_succ_cons, List.foldlM_cons, first]
    exact earlier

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

/-- A builder deposit with the builder prefix rejects a matching position of `2^64` or more. -/
theorem processBuilderDepositRequest_error_of_le {request : BuilderDepositRequest}
    {position : Fin (state.builders gloas).data.size}
    (credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    (found : findBuilderByPubkey state gloas request.pubkey = some position)
    (large : 2 ^ 64 ≤ position.val) :
    processBuilderDepositRequest config checks state gloas request =
      .error (.accessor (.arith .overflow)) := by
  simp [processBuilderDepositRequest, credential, found, liftAccessor, liftArith, ofNatChecked,
    ofNat?, Nat.not_lt.mpr large, Except.mapError, bind, Except.bind]

/-- A builder exit rejects a matching position of `2^64` or more before testing its activity. -/
theorem processBuilderExitRequest_error_of_le {request : BuilderExitRequest}
    {position : Fin (state.builders gloas).data.size}
    (found : findBuilderByPubkey state gloas request.pubkey = some position)
    (large : 2 ^ 64 ≤ position.val) :
    processBuilderExitRequest config state gloas request =
      .error (.accessor (.arith .overflow)) := by
  simp [processBuilderExitRequest, found, liftAccessor, liftArith, ofNatChecked,
    ofNat?, Nat.not_lt.mpr large, Except.mapError, bind, Except.bind]

end EthLib.Consensus
