module

public import EthLib.Consensus.Proofs.Transition.BuilderDebt
public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.WithdrawalRun

/-!
# Proofs: what a block credits and debits to each builder key

[EIP-8282] tops up a known key without a signature, and registers a new key only with one.

A new key may reuse an index ([EIP-7732]).

It is the first with a balance of 0 whose withdrawable epoch has come: Gloas beacon chain spec.

[EIP-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#consensus-layer-processing
[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#builder-index-reuse
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Balance contribution of one builder row to a given key. -/
private def builderKeyBalance (key : BLSPubkey) (builder : Builder) : Nat :=
  if builder.pubkey = key then builder.balance.toNat else 0

/-- Total balance held across all registry rows for a given key. -/
private def builderKeyBalanceSum (key : BLSPubkey) (builders : Array Builder) : Nat :=
  (builders.toList.map (builderKeyBalance key)).sum

/-- One deposit writes a single unreusable row: its own key's, or one a signed deposit may take. -/
private def BuilderDepositWrite (epoch : Epoch) (before after : Array Builder) (key : BLSPubkey)
    (amount : Nat) (valid : Prop) : Prop :=
  ∃ (index : Nat) (builder : Builder), after[index]? = some builder ∧ builder.pubkey = key ∧
    isReusableBuilder epoch builder = false ∧
    ((before[index]?).map Builder.pubkey = some key ∨ valid) ∧
    (∀ old : Builder, before[index]? = some old → isReusableBuilder epoch old = false →
      old.pubkey = key) ∧
    (∀ other, index ≠ other → after[other]? = before[other]?) ∧
    ∀ target, builderKeyBalanceSum target after =
      builderKeyBalanceSum target before + if key = target then amount else 0

/-- Updating one registry row satisfies the single-row deposit write specification. -/
private theorem builderDepositWrite_set {epoch : Epoch} {builders : Array Builder}
    {index amount : Nat} {key : BLSPubkey} {valid : Prop} {builder : Builder}
    (inside : index < builders.size) (sameKey : builder.pubkey = key)
    (unreusable : isReusableBuilder epoch builder = false)
    (old : builders[index].pubkey = key ∨ isReusableBuilder epoch builders[index] = true ∧ valid)
    (added : builder.balance.toNat = builders[index].balance.toNat + amount) :
    BuilderDepositWrite epoch builders (builders.set index builder) key amount valid := by
  refine ⟨index, builder, Array.getElem?_set_self inside, sameKey, unreusable, ?_, ?_,
    fun _ ne => Array.getElem?_set_ne inside ne, fun target => ?_⟩
  · rw [Array.getElem?_eq_getElem inside, Option.map_some]
    exact old.imp (congrArg some) And.right
  · simp only [Array.getElem?_eq_getElem inside, Option.some.injEq]
    rintro _ rfl kept
    exact old.resolve_right fun reusable => by simp [reusable.1] at kept
  · have sumEq := sum_set_add (l := builders.toList.map (builderKeyBalance target))
      (i := index) (by simpa using inside) (builderKeyBalance target builder)
    simp only [List.getElem_map, Array.getElem_toList] at sumEq
    simp only [builderKeyBalanceSum, Array.toList_set, List.map_set]
    have delta : builderKeyBalance target builder =
        builderKeyBalance target builders[index] + if key = target then amount else 0 := by
      rcases old with eq | ⟨reusable, -⟩
      · by_cases same : key = target <;> simp [builderKeyBalance, sameKey, eq, added, same]
      · simp only [isReusableBuilder, Bool.and_eq_true, beq_iff_eq] at reusable
        simp [builderKeyBalance, sameKey, added, reusable.2]
    omega

/-- A builder that has not started to exit is not reusable before the far future epoch. -/
private theorem isReusableBuilder_eq_false_of_far {epoch : Epoch} {builder : Builder}
    (notFar : epoch ≠ FAR_FUTURE_EPOCH) (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    isReusableBuilder epoch builder = false := by
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have below := epoch.toNat_lt
  have apart : epoch.toNat ≠ FAR_FUTURE_EPOCH.toNat := fun same => notFar (UInt64.toNat_inj.mp same)
  simp only [isReusableBuilder, far, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    UInt64.le_iff_toNat_le]
  omega

/-- A builder-prefixed deposit writes one row, or changes nothing for a new key it rejects. -/
private theorem processBuilderDepositRequest_write {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {request : BuilderDepositRequest}
    -- An exit takes a positive delay before its builder is withdrawable.
    (delay : 0 < config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat)
    -- The current epoch is not the far future epoch.
    (notFar : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    -- The request carries the builder withdrawal prefix.
    (cred : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    -- Processing the deposit request succeeds.
    (ok : processBuilderDepositRequest config checks state gloas request = .ok after) :
    -- The result of the signature check, or nothing when the check fails with an error.
    let sig := (isValidBuilderDepositSignature config checks request).toOption
    -- Either an absent key with an unaccepted signature leaves the state unchanged.
    (after = state ∧ request.pubkey ∉ builderKeys state gloas ∧ sig ≠ some true) ∨
      -- Or one registry row receives the deposit amount.
      BuilderDepositWrite (getCurrentEpoch state) (state.builders gloas).data
        (after.builders gloas).data request.pubkey request.amount.toNat (sig = some true) := by
  unfold processBuilderDepositRequest at ok
  simp only [cred, Bool.true_eq_false, ↓reduceIte] at ok
  cases found : findBuilderByPubkey state gloas request.pubkey with
  | some index =>
    simp only [found, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, -, rest⟩ := ok
    have hit := beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp found).1
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    split at rest
    · rename_i exited
      simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
        pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨withdrawable, withdrawableOk, balance, balanceOk, rfl⟩ := rest
      -- An exited builder with a balance of 0 becomes withdrawable only after the delay.
      have later := (addChecked_ok_iff.mp withdrawableOk).2
      refine .inr (builderDepositWrite_set index.isLt hit ?_ (.inl hit)
        (addChecked_ok_iff.mp balanceOk).2)
      simp only [isReusableBuilder, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        UInt64.le_iff_toNat_le]
      omega
    · rename_i kept
      simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
        pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, rfl, balance, balanceOk, rfl⟩ := rest
      have added := (addChecked_ok_iff.mp balanceOk).2
      refine .inr (builderDepositWrite_set index.isLt hit ?_ (.inl hit) added)
      by_cases far : (state.builders gloas).data[index].withdrawableEpoch = FAR_FUTURE_EPOCH
      · exact isReusableBuilder_eq_false_of_far notFar far
      -- A builder that has started to exit and keeps its epoch has a positive balance.
      have positive : (state.builders gloas).data[index].balance ≠ 0 := fun zero => kept ⟨far, zero⟩
      simp only [isReusableBuilder, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      right
      intro zero
      apply positive
      apply UInt64.toNat_inj.mp
      have := congrArg UInt64.toNat zero
      simp only [UInt64.toNat_zero] at this ⊢
      omega
  | none =>
    simp only [found, bind_ok_iff] at ok
    obtain ⟨accepted, sigOk, rest⟩ := ok
    cases accepted
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
      exact .inl ⟨rest.symm, findBuilderByPubkey_eq_none_iff.mp found,
        by simp [sigOk, Except.toOption]⟩
    · simp only [↓reduceIte] at rest
      have valid : (isValidBuilderDepositSignature config checks request).toOption = some true := by
        simp [sigOk, Except.toOption]
      unfold addBuilderToRegistry at rest
      simp only [bind_ok_iff, liftAccessor_ok] at rest
      obtain ⟨_, -, rest⟩ := rest
      right
      split at rest
      · rename_i inside
        cases rest
        have reusable := isReusableBuilder_of_getIndexForNewBuilder_lt inside
        have zero := reusable
        simp only [isReusableBuilder, Bool.and_eq_true, beq_iff_eq] at zero
        exact builderDepositWrite_set inside rfl (isReusableBuilder_eq_false_of_far notFar rfl)
          (.inr ⟨reusable, valid⟩) (by simp [zero.2])
      · cases rest
        refine ⟨(state.builders gloas).data.size, _, Array.getElem?_push_size, rfl,
          isReusableBuilder_eq_false_of_far notFar rfl, .inr valid, ?_, fun other ne => ?_,
          fun target => ?_⟩
        · simp
        · simp [Array.getElem?_push, Ne.symm ne]
        · simp [builderKeyBalanceSum, builderKeyBalance]

/-- Total amount of builder deposits credited to a key, given its start and end key lists. -/
private def creditedBuilderDepositAmount (config : Config) (checks : SignatureChecks)
    (key : BLSPubkey) (beforeKeys afterKeys : List BLSPubkey)
    (requests : List BuilderDepositRequest) : Nat :=
  let matchesKey := requests.filter fun d =>
    isBuilderWithdrawalCredential d.withdrawalCredentials && (d.pubkey == key)
  let kept := if (key, key) ∈ beforeKeys.zip afterKeys then matchesKey else
    matchesKey.dropWhile fun d =>
      (isValidBuilderDepositSignature config checks d).toOption != some true
  (kept.map (·.amount.toNat)).sum

/-- The key list holds, at each index, the key of the builder there. -/
private theorem builderKeys_getElem? (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (index : Nat) :
    (builderKeys state gloas)[index]? =
      ((state.builders gloas).data[index]?).map Builder.pubkey := by
  rw [builderKeys, List.getElem?_map, Array.getElem?_toList]

/-- Unreusable builders keep their keys at their indices, and the credited suffix gives the sum. -/
private theorem foldlM_processBuilderDepositRequest_keyBalance {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} (key : BLSPubkey)
    {requests : List BuilderDepositRequest}
    -- An exit takes a positive delay before its builder is withdrawable.
    (delay : 0 < config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots in an epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Processing all requests in order takes `state` to `after`.
    (ok : requests.foldlM (processBuilderDepositRequest config checks · gloas ·) state =
      .ok after) :
    -- Builders not reusable at the start keep their registry indices.
    (∀ (index : Nat) (builder : Builder), (state.builders gloas).data[index]? = some builder →
      isReusableBuilder (getCurrentEpoch state) builder = false →
        (builderKeys after gloas)[index]? = some builder.pubkey) ∧
    -- The closing balance sum for `key` adds the credited deposit suffix.
    builderKeyBalanceSum key (after.builders gloas).data =
      builderKeyBalanceSum key (state.builders gloas).data +
        creditedBuilderDepositAmount config checks key (builderKeys state gloas)
          (builderKeys after gloas) requests := by
  induction requests generalizing state with
  | nil =>
    cases ok
    exact ⟨fun index builder found _ => by rw [builderKeys_getElem?, found]; rfl,
      by simp [creditedBuilderDepositAmount]⟩
  | cons d rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, step, restOk⟩ := ok
    obtain ⟨pins, sumEq⟩ := ih restOk
    -- A deposit keeps the slot, so the reuse test reads one epoch through the list.
    have epoch : getCurrentEpoch middle = getCurrentEpoch state := by
      simp only [getCurrentEpoch, (payloadInputs_processBuilderDepositRequest step).slot]
    rw [epoch] at pins
    cases cred : isBuilderWithdrawalCredential d.withdrawalCredentials
    · have eq := processBuilderDepositRequest_of_not_builder (config := config) (checks := checks)
        (state := state) (gloas := gloas) cred
      cases Except.ok.inj (step.symm.trans eq)
      exact ⟨pins, by simpa [creditedBuilderDepositAmount, cred] using sumEq⟩
    rcases processBuilderDepositRequest_write delay (getCurrentEpoch_ne_farFuture twoSlots state)
      cred step with ⟨eq, absent, bad⟩ | write
    · subst middle
      refine ⟨pins, ?_⟩
      by_cases same : d.pubkey = key
      · rw [same] at absent
        have lost : (key, key) ∉ (builderKeys state gloas).zip (builderKeys after gloas) :=
          fun mem => absent (List.of_mem_zip mem).1
        simpa [creditedBuilderDepositAmount, cred, same, lost, List.dropWhile_cons, bad] using sumEq
      · simpa [creditedBuilderDepositAmount, cred, same] using sumEq
    obtain ⟨index, builder, atRow, sameKey, unreusable, old, kept, other, delta⟩ := write
    have lasts : (builderKeys after gloas)[index]? = some d.pubkey := by
      rw [← sameKey]
      exact pins index builder atRow unreusable
    refine ⟨?_, ?_⟩
    · intro j oldBuilder found held
      by_cases sameIdx : index = j
      · subst j
        rw [kept oldBuilder found held, lasts]
      · exact pins j oldBuilder ((other j sameIdx).trans found) held
    rw [sumEq, delta, Nat.add_assoc]
    apply congrArg (_ + ·)
    by_cases same : d.pubkey = key
    · rw [same] at old lasts sameKey
      have tail : (key, key) ∈ (builderKeys middle gloas).zip (builderKeys after gloas) :=
        List.mem_iff_getElem?.mpr ⟨index, List.getElem?_zip_eq_some.mpr
          ⟨by rw [builderKeys_getElem?, atRow, Option.map_some, sameKey], lasts⟩⟩
      rcases old with hit | valid
      · have start : (key, key) ∈ (builderKeys state gloas).zip (builderKeys after gloas) :=
          List.mem_iff_getElem?.mpr ⟨index, List.getElem?_zip_eq_some.mpr
            ⟨(builderKeys_getElem? state gloas index).trans hit, lasts⟩⟩
        simp [creditedBuilderDepositAmount, cred, same, start, tail]
      · simp [creditedBuilderDepositAmount, cred, same, tail, valid]
    · have sameZip : ((key, key) ∈ (builderKeys middle gloas).zip (builderKeys after gloas)) ↔
          ((key, key) ∈ (builderKeys state gloas).zip (builderKeys after gloas)) := by
        simp only [List.mem_iff_getElem?, List.getElem?_zip_eq_some]
        apply exists_congr
        intro j
        by_cases sameIdx : index = j
        · subst j
          simp [lasts, same]
        · rw [builderKeys_getElem? middle, builderKeys_getElem? state, other j sameIdx]
      simp [creditedBuilderDepositAmount, cred, same, sameZip]

/-- Builder exit requests leave both the key list and every key's balance sum unchanged. -/
private theorem foldlM_processBuilderExitRequest_keyBalance {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} (key : BLSPubkey)
    {requests : List BuilderExitRequest}
    (ok : requests.foldlM (processBuilderExitRequest config · gloas ·) state = .ok after) :
    builderKeys after gloas = builderKeys state gloas ∧
      builderKeyBalanceSum key (after.builders gloas).data =
        builderKeyBalanceSum key (state.builders gloas).data := by
  refine foldlM_ok_rel (fun x y => builderKeys y gloas = builderKeys x gloas ∧
    builderKeyBalanceSum key (y.builders gloas).data =
      builderKeyBalanceSum key (x.builders gloas).data) (fun _ => ⟨rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩) ?_ ok
  intro x d y step
  rcases processBuilderExitRequest_cases step with rfl | ⟨index, -, -, -, -, exit⟩
  · exact ⟨rfl, rfl⟩
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exit
  have keep {α : Type} (f : Builder → α) := List.set_getElem_self
    (as := (x.builders gloas).data.toList.map f) (i := index.val.toUInt64.toNat)
    (by simpa using inside)
  simp only [builderKeys, builderKeyBalanceSum, BeaconState.putBuilder, Array.toList_set,
    List.map_set]
  constructor
  · simpa using keep Builder.pubkey
  · exact congrArg List.sum (by simpa [builderKeyBalance] using keep (builderKeyBalance key))

/-- Processing the parent execution payload adds the credited builder deposit suffix to each key. -/
private theorem processParentExecutionPayload_builderKeyBalance {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} (key : BLSPubkey)
    {body : BeaconBlockBody preset fork}
    -- Processing the parent execution payload succeeds.
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    -- An exit takes a positive delay before its builder is withdrawable.
    (delay : 0 < config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots in an epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    -- The closing balance sum for `key` adds the credited parent deposit suffix.
    builderKeyBalanceSum key (after.builders gloas).data =
      builderKeyBalanceSum key (state.builders gloas).data +
        creditedBuilderDepositAmount config checks key (builderKeys state gloas)
          (builderKeys after gloas)
          ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList := by
  rcases processParentExecutionPayload_ok ok with ⟨-, empty, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, settle, dep, wd, cons, add, exit, -, -, rfl⟩
  · obtain ⟨-, -, -, builderDepositsEmpty, -⟩ := ExecutionRequests.isEmpty_iff.mp empty
    simp [creditedBuilderDepositAmount, builderDepositsEmpty]
  have before := (builderFrame_validatorRequests dep wd cons).builders.trans
    (settleParentPayment_builders settle)
  obtain ⟨keys, bal⟩ := foldlM_processBuilderExitRequest_keyBalance key exit
  have sumEq := (foldlM_processBuilderDepositRequest_keyBalance key delay twoSlots add).2
  unfold builderKeys at keys sumEq ⊢
  simp only [before] at sumEq
  simpa only [keys, bal] using sumEq

/-- Sum of closing balances plus tagged withdrawals across all registry rows for a key. -/
private def builderKeyBalanceWithWithdrawals (key : BLSPubkey) (withdrawals : Array Withdrawal)
    (builders : Array Builder) : Nat :=
  (builders.toList.zipIdx.map fun entry =>
    if entry.1.pubkey = key then
      entry.1.balance.toNat +
        withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex entry.2.toUInt64)
    else 0).sum

/-- Processing withdrawals preserves the key list and charges each builder row its tagged debits. -/
private theorem processWithdrawals_builderKeyBalance
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    {state after : BeaconState preset fork}
    -- The builder key whose balance is tracked.
    (key : BLSPubkey)
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- Each builder's pending debt is at most its balance, as after the parent payment settles.
    (settled : BuilderDebtSettled state gloas)
    -- Validator indices fit below the builder flag.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- Builder indices fit below the builder flag.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- Processing withdrawals succeeds.
    (ok : processWithdrawals state capella payload = .ok after) :
    -- The builder key list stays unchanged.
    builderKeys after gloas = builderKeys state gloas ∧
      -- Closing balances plus tagged withdrawals, counted after a full parent, equal opening ones.
      builderKeyBalanceWithWithdrawals key
        (if isParentBlockFull state gloas then (after.payloadExpectedWithdrawals gloas).data
          else #[])
        (after.builders gloas).data =
      builderKeyBalanceSum key (state.builders gloas).data := by
  constructor
  · apply List.ext_getElem?
    intro index
    rw [builderKeys_getElem?, builderKeys_getElem?, processWithdrawals_builderKeys ok]
  apply congrArg List.sum
  apply List.ext_getElem (by simp [processWithdrawals_builders_size ok])
  intro index ht hs
  simp only [List.length_map, List.length_zipIdx, Array.length_toList] at ht hs
  have keyEq := processWithdrawals_builderKeys (gloas := gloas) ok index
  simp only [Array.getElem?_eq_getElem ht, Array.getElem?_eq_getElem hs,
    Option.map_some, Option.some.injEq] at keyEq
  simp only [List.getElem_map, List.getElem_zipIdx, Array.getElem_toList, Nat.zero_add,
    builderKeyBalance, keyEq]
  rcases (processWithdrawals_eq_ok_iff_of_le gloas).mp ok with ⟨empty, rfl⟩ | ⟨full, -⟩
  · simp [empty, withdrawnFrom]
  obtain ⟨expected, get, -, record⟩ := processWithdrawals_recorded gloas full ok
  have fits : index.toUInt64.toNat = index := toNat_toUInt64 (by omega)
  have paid := settled.processWithdrawals_builderBalance validatorsFit buildersFit full get ok
    (index := index.toUInt64) (by rwa [fits])
  simp only [builderBalance, fits, Array.getElem?_eq_getElem ht, Array.getElem?_eq_getElem hs]
    at paid
  simp only [full, ↓reduceIte, record, paid]

/-- For every builder key, a block's withdrawals and credited deposits account for its balance. -/
theorem processBlock_builderKeyBalance_eq {gloas : .glamsterdam ≤ fork}
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Processing the block takes `state` to `after`.
    (ok : processBlock config checks engine state block = .ok after)
    -- The builder debt invariant holds at the start, so no builder withdrawal is cut short.
    (debt : BuilderDebtCovered state gloas)
    -- Assumed, as no block bounds it: at most `2^40` final validators (EIP-7732, §Index flags).
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- Assumed: at most `2^40` final builders, so each flagged index names one builder.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The builder exit delay is positive: `2^6` epochs on mainnet (EIP-7732, §Time parameters).
    (delay : 0 < config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Any builder key, held by one row or by none; a run never holds it in several.
    (key : BLSPubkey) :
    -- The parent builder deposits of the block in order.
    let raw := ((block.body.parentExecutionRequests gloas).builderDeposits gloas).data.toList
    -- Those carrying the builder prefix and naming `key`.
    let matching := raw.filter fun d =>
      isBuilderWithdrawalCredential d.withdrawalCredentials && (d.pubkey == key)
    -- All matching deposits count if one index keeps `key`; else from the first accepted signature.
    --
    -- The choice reads the state after the block, so it checks an outcome but does not predict one.
    let credited := if (key, key) ∈ (builderKeys state gloas).zip (builderKeys after gloas) then
      matching
    else
      matching.dropWhile fun d =>
        (isValidBuilderDepositSignature config checks d).toOption != some true
    -- The final withdrawal record counts only when the block builds on the parent payload.
    let withdrawals := if (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash then
      (after.payloadExpectedWithdrawals gloas).data
    else #[]
    -- Closing balances plus tagged withdrawals equal opening balances plus credited deposits.
    ((after.builders gloas).data.toList.zipIdx.map fun entry =>
      if entry.1.pubkey = key then
        entry.1.balance.toNat +
          withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex entry.2.toUInt64)
      else 0).sum =
      ((state.builders gloas).data.toList.map fun builder =>
        if builder.pubkey = key then builder.balance.toNat else 0).sum +
        (credited.map (·.amount.toNat)).sum := by
  obtain ⟨parented, headed, withdrawn, _, _, _, payload, parentedOk, headedOk, withdrawnOk, bidOk,
    votedFrame, operatedOk, syncedFrame, grows, size⟩ := processBlock_gloas_steps gloas ok
  have final : after.builders = withdrawn.builders :=
    syncedFrame.builders.trans ((processOperations_builders gloas operatedOk).trans
      (votedFrame.builders.trans (processExecutionPayloadBid_builders gloas bidOk)))
  have recorded : after.payloadExpectedWithdrawals = withdrawn.payloadExpectedWithdrawals := by
    obtain ⟨_, _, _, other, parentedRun, headedRun, withdrawnRun, -, -, kept⟩ :=
      payloadExpectedWithdrawals_processBlock gloas ok
    cases Except.ok.inj (parentedRun.symm.trans parentedOk)
    cases Except.ok.inj (headedRun.symm.trans headedOk)
    rw [Until.eq_of_not_lt (Nat.not_lt_of_ge gloas) other payload] at withdrawnRun
    cases Except.ok.inj (withdrawnRun.symm.trans withdrawnOk)
    exact kept
  have header : headed.builders = parented.builders := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    rfl
  have full := isParentBlockFull_iff_of_processBlock ok parentedOk headedOk
  obtain ⟨keys, paid⟩ := processWithdrawals_builderKeyBalance key
    (debt.headed parentedOk headedOk).1 (Nat.le_trans grows validatorsFit) (size ▸ buildersFit)
    withdrawnOk
  have sumEq := processParentExecutionPayload_builderKeyBalance key parentedOk delay twoSlots
  unfold builderKeys at keys sumEq
  rw [header] at keys paid
  simp only [full, ← recorded, ← final] at paid keys
  rw [← keys] at sumEq
  exact paid.trans sumEq

end EthLib.Consensus
