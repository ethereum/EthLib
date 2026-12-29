module

public import EthLib.Consensus.Proofs.Transition.BuilderDebt
public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock

/-!
# Proofs: a builder keeps its key and its payout address until a new builder replaces it

The payout address of a builder receives the balance that is left once it has exited.

[EIP-8282] lets anybody top up a builder, and promises that a top-up never changes this address.

From Gloas, a block runs deposits of builders, then writes only balances and withdrawable epochs.

A deposit of a new builder replaces a builder only once its balance is 0.

With at least two slots in an epoch, the new builder has another key.

Across a block, each key gains the deposits credited to it and loses the withdrawals it pays.

[EIP-8282]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#one-request-for-deposits-and-top-ups
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## What a deposit does to the registry -/

/-- Registrations agree exactly when only the balance and the withdrawable epoch may differ. -/
theorem Builder.registration_eq_iff {builder other : Builder} :
    other.registration = builder.registration ↔
      ∃ balance withdrawableEpoch, other = { builder with balance, withdrawableEpoch } := by
  constructor
  · intro same
    exact ⟨other.balance, other.withdrawableEpoch, congrArg (fun registration : Builder =>
      { registration with
        balance := other.balance
        withdrawableEpoch := other.withdrawableEpoch }) same⟩
  · rintro ⟨_, _, rfl⟩
    rfl

/-- What holds of a builder that a step replaces, at the epoch of the step.

With a delay of 0 for an exit, it also holds of some builders that no step replaces. -/
def BuilderSpent (config : Config) (epoch : Epoch) (builder : Builder) : Prop :=
  -- The balance is 0.
  builder.balance = 0 ∧
    -- With a positive delay of an exit, the withdrawable epoch has been reached.
    (0 < config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat → builder.withdrawableEpoch ≤ epoch)

/-- A new builder that a block adds to the builders of the registry, at an epoch. -/
structure BuilderJoins (config : Config) (checks : SignatureChecks) (epoch : Epoch)
    (builders : Array Builder) (new : Builder) : Prop where
  /-- No builder of the registry has its key. -/
  fresh : new.pubkey ∉ builders.toList.map (·.pubkey)
  /-- The check accepts a builder deposit of its balance under its key, naming its address. -/
  accepted : ∃ withdrawalCredentials signature,
    credentialAddress withdrawalCredentials = new.executionAddress ∧
      isValidDepositMessageSignature config checks DOMAIN_BUILDER_DEPOSIT new.pubkey
        withdrawalCredentials new.balance signature = .ok true
  /-- Its deposit epoch is the epoch of the block. -/
  deposited : new.depositEpoch = epoch
  /-- It has not started to exit. -/
  unexited : new.withdrawableEpoch = FAR_FUTURE_EPOCH

/-- What one deposit of a block may do to the builders of the registry, at an epoch. -/
inductive BuilderDepositStep (config : Config) (checks : SignatureChecks) (epoch : Epoch) :
    Array Builder → Array Builder → Prop
  /-- A new builder takes the position of a reusable one. -/
  | replaced {builders : Array Builder} {new : Builder} {i : Nat} (inside : i < builders.size) :
    isReusableBuilder epoch builders[i] = true → BuilderJoins config checks epoch builders new →
    BuilderDepositStep config checks epoch builders (builders.set i new)
  /-- A new builder joins at the end. -/
  | added {builders : Array Builder} {new : Builder} :
    BuilderJoins config checks epoch builders new →
    BuilderDepositStep config checks epoch builders (builders.push new)
  /-- A top-up keeps the registration of a builder, and makes no builder spent or exited. -/
  | toppedUp {builders : Array Builder} {new : Builder} {i : Nat} (inside : i < builders.size) :
    new.registration = builders[i].registration →
    (BuilderSpent config epoch new → BuilderSpent config epoch builders[i]) →
    (builders[i].withdrawableEpoch = FAR_FUTURE_EPOCH →
      new.withdrawableEpoch = FAR_FUTURE_EPOCH) →
    BuilderDepositStep config checks epoch builders (builders.set i new)

/-- Some deposits run on the builders, and then every registration stays. -/
def BuilderRegistryStep (config : Config) (checks : SignatureChecks) (epoch : Epoch)
    (before after : Array Builder) : Prop :=
  ∃ deposited, Relation.ReflTransGen (BuilderDepositStep config checks epoch) before deposited ∧
    after.map Builder.registration = deposited.map Builder.registration

namespace BuilderRegistryStep

variable {epoch : Epoch} {before after : Array Builder}

/-- A step removes no position of the registry. -/
theorem size_le (step : BuilderRegistryStep config checks epoch before after) :
    before.size ≤ after.size := by
  obtain ⟨deposited, deposits, kept⟩ := step
  have size : after.size = deposited.size := by simpa using congrArg Array.size kept
  rw [size]
  clear kept size
  induction deposits with
  | refl => exact Nat.le_refl _
  | tail _ step ih => cases step <;> grind

/-- Each builder after a step keeps the registration at its position, or it joined in the step. -/
theorem kept_or_joined (step : BuilderRegistryStep config checks epoch before after)
    -- The builder at position `n` after the step.
    {n : Nat} {new : Builder} (found : after[n]? = some new) :
    -- Either a builder at position `n` before the step has the same registration.
    (∃ old, before[n]? = some old ∧ new.registration = old.registration) ∨
      -- Or the deposit epoch of the new builder is the epoch of the step.
      new.depositEpoch = epoch ∧
        -- A builder at position `n` before the step was spent.
        ∀ old, before[n]? = some old → BuilderSpent config epoch old ∧
          -- The new one has another key, except at the far future epoch.
          (epoch ≠ FAR_FUTURE_EPOCH → new.pubkey ≠ old.pubkey) := by
  obtain ⟨deposited, deposits, kept⟩ := step
  -- A builder that the deposits keep is spent after them only if it was spent before them.
  --
  -- A builder that joined in them has not started to exit.
  have held : ∀ last, deposited[n]? = some last →
      (∃ old, before[n]? = some old ∧ last.registration = old.registration ∧
        (BuilderSpent config epoch last → BuilderSpent config epoch old)) ∨
      last.withdrawableEpoch = FAR_FUTURE_EPOCH ∧ last.depositEpoch = epoch ∧
        ∀ old, before[n]? = some old → BuilderSpent config epoch old ∧
          (epoch ≠ FAR_FUTURE_EPOCH → last.pubkey ≠ old.pubkey) := by
    clear kept
    induction deposits with
    | refl => exact fun last read => .inl ⟨last, read, rfl, id⟩
    | @tail middle _ deposits step ih =>
      intro last read
      cases step with
      | @replaced _ i inside reusable joins =>
        rw [Array.getElem?_set inside] at read
        split at read
        · rename_i here
          subst here
          cases read
          refine .inr ⟨joins.unexited, joins.deposited, fun old oldRead => ?_⟩
          simp only [isReusableBuilder, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq] at reusable
          rcases ih _ (Array.getElem?_eq_getElem inside) with
            ⟨first, firstRead, keep, back⟩ | ⟨unexited, -, facts⟩
          · -- The registry lacks the key that joins, and it held the key of the old builder.
            obtain rfl := Option.some.inj (oldRead.symm.trans firstRead)
            exact ⟨back ⟨reusable.2, fun _ => reusable.1⟩, fun _ same => joins.fresh
              (List.mem_map.mpr ⟨middle[i], Array.getElem_mem_toList inside,
                (congrArg Builder.pubkey keep).trans same.symm⟩)⟩
          · -- A builder that joined in this step is reusable only at the far future epoch.
            exact ⟨(facts old oldRead).1, fun early => absurd
              (UInt64.le_antisymm (le_farFuture epoch) (unexited ▸ reusable.1)) early⟩
        · exact ih last read
      | added joins =>
        rw [Array.getElem?_push] at read
        split at read
        · rename_i atEnd
          cases read
          refine .inr ⟨joins.unexited, joins.deposited, fun old oldRead => ?_⟩
          -- The end lies past every position from before the step.
          have inside := (Array.getElem?_eq_some_iff.mp oldRead).1
          have grown := size_le ⟨_, deposits, rfl⟩
          exfalso
          omega
        · exact ih last read
      | @toppedUp _ i inside same back unexited =>
        rw [Array.getElem?_set inside] at read
        split at read
        · rename_i here
          subst here
          cases read
          rcases ih _ (Array.getElem?_eq_getElem inside) with
            ⟨old, oldRead, keep, spent⟩ | ⟨far, atEpoch, facts⟩
          · exact .inl ⟨old, oldRead, same.trans keep, spent ∘ back⟩
          · exact .inr ⟨unexited far, (congrArg Builder.depositEpoch same).trans atEpoch,
              fun old oldRead => ⟨(facts old oldRead).1, fun early equal =>
                (facts old oldRead).2 early ((congrArg Builder.pubkey same).symm.trans equal)⟩⟩
        · exact ih last read
  have same := congrArg (·[n]?) kept
  simp only [Array.getElem?_map, found, Option.map_some] at same
  obtain ⟨last, read, same⟩ := Option.map_eq_some_iff.mp same.symm
  rcases held last read with ⟨old, oldRead, keep, -⟩ | ⟨-, atEpoch, facts⟩
  · exact .inl ⟨old, oldRead, same.symm.trans keep⟩
  · exact .inr ⟨(congrArg Builder.depositEpoch same).symm.trans atEpoch,
      fun old oldRead => ⟨(facts old oldRead).1, fun early equal =>
        (facts old oldRead).2 early ((congrArg Builder.pubkey same).trans equal)⟩⟩

end BuilderRegistryStep

/-! ## The steps of a chain -/

/-- A balance that a top-up leaves at 0 was 0 before it. -/
private theorem balance_eq_zero_of_topUp {old amount balance : Gwei}
    (sum : balance.toNat = old.toNat + amount.toNat) (zero : balance = 0) : old = 0 := by
  subst zero
  exact UInt64.toNat_inj.mp (by simp at sum ⊢; omega)

/-- A builder deposit request is at most one deposit on the builders of the registry. -/
theorem builderDepositStep_processBuilderDepositRequest {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    Relation.ReflGen (BuilderDepositStep config checks (getCurrentEpoch state))
      (state.builders gloas).data (after.builders gloas).data := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact .refl
  split at computed
  · -- A new key joins only when the check accepts a signature under it.
    rename_i unknown
    have fresh := findBuilderByPubkey_eq_none_iff.mp unknown
    obtain ⟨accepted, acceptedOk, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · rename_i yes
      subst yes
      unfold addBuilderToRegistry at computed
      simp only [bind_ok_iff] at computed
      obtain ⟨_, -, computed⟩ := computed
      split at computed
      · rename_i inside
        cases computed
        exact .single (.replaced inside (isReusableBuilder_of_getIndexForNewBuilder_lt inside)
          { fresh, accepted := ⟨_, _, rfl, acceptedOk⟩, deposited := rfl, unexited := rfl })
      · cases computed
        exact .single (.added
          { fresh, accepted := ⟨_, _, rfl, acceptedOk⟩, deposited := rfl, unexited := rfl })
    · cases computed
      exact .refl
  · rename_i index _
    dsimp only at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · -- An empty builder that has exited waits for the delay again, so it is not spent.
      rename_i exited
      obtain ⟨withdrawable, withdrawableOk, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at withdrawableOk
      cases computed
      refine .single (.toppedUp index.isLt rfl (fun spent => ⟨exited.2, fun delay => ?_⟩)
        fun unexited => absurd unexited exited.1)
      have reached := UInt64.le_iff_toNat_le.mp (spent.2 delay)
      dsimp only at reached
      omega
    · -- Any other builder keeps its withdrawable epoch, and its balance does not fall.
      obtain ⟨_, same, computed⟩ := bind_ok_iff.mp computed
      cases same
      obtain ⟨balance, balanceOk, computed⟩ := bind_ok_iff.mp computed
      rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at balanceOk
      cases computed
      exact .single (.toppedUp index.isLt rfl (fun spent =>
        ⟨balance_eq_zero_of_topUp balanceOk.2 spent.1, spent.2⟩) id)

/-- A builder exit request keeps every registration. -/
theorem map_registration_processBuilderExitRequest {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    (after.builders gloas).data.map Builder.registration =
      (state.builders gloas).data.map Builder.registration := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · rfl
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
  simp only [BeaconState.putBuilder]
  grind [Builder.registration]

/-- Only the builder deposits of a full parent can change a registration. -/
private theorem builderDeposits_processParentExecutionPayload
    -- The states are at Gloas or later.
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    -- The parent payload step succeeds.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- Either the state stays unchanged or the block applies the deposits of a full parent.
    after = state ∨ ∃ start deposited,
      ParentBuilderDepositsStart config state gloas body start ∧
      -- Processing begins with the original slot and registry.
      start.slot = state.slot ∧ start.builders = state.builders ∧
      -- The builder deposits run in order.
      ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) start = .ok deposited ∧
      -- Exits keep all registrations.
      (after.builders gloas).data.map Builder.registration =
        (deposited.builders gloas).data.map Builder.registration := by
  rcases processParentExecutionPayload_cases computed with ⟨-, -, rfl⟩ | ⟨full, root, applied⟩
  · exact .inl rfl
  obtain ⟨_, _, _, consolidated, deposited, _, _, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, -, rfl⟩ := applyParentExecutionPayload_ok applied
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  refine .inr ⟨consolidated, deposited,
    ⟨full, root, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk⟩,
    ?_, ?_, buildersOk, ?_⟩
  · rw [frame.slot, settleParentPayment_eq settledOk]
  · rw [frame.builders, settleParentPayment_eq settledOk]
  · exact foldlM_ok_invariant (fun s => (s.builders gloas).data.map
      Builder.registration = (deposited.builders gloas).data.map Builder.registration)
      (fun _ _ _ held ok => (map_registration_processBuilderExitRequest ok).trans held) rfl
      exitsOk

/-- The payload of the parent runs some deposits of builders, then keeps every registration. -/
theorem builderRegistryStep_processParentExecutionPayload {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BuilderRegistryStep config checks (getCurrentEpoch state) (state.builders gloas).data
      (after.builders gloas).data := by
  rcases builderDeposits_processParentExecutionPayload computed with rfl |
    ⟨_, _, -, slot, builders, buildersOk, kept⟩
  · exact ⟨_, .refl, rfl⟩
  -- The deposits of builders all run at the slot of the block.
  have deposits := foldlM_ok_invariant (fun s => s.slot = state.slot ∧
      Relation.ReflTransGen (BuilderDepositStep config checks (getCurrentEpoch state))
        (state.builders gloas).data (s.builders gloas).data)
    (fun _ _ _ held ok => by
      have more := (builderDepositStep_processBuilderDepositRequest ok).to_reflTransGen
      rw [getCurrentEpoch, held.1] at more
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact ⟨held.1, held.2.trans more⟩)
    ⟨slot, by rw [builders]⟩ buildersOk
  exact ⟨_, deposits.2, kept⟩

/-- After processing the parent payload, the rest of the block keeps every registration. -/
private theorem registrations_processBlock (gloas : .glamsterdam ≤ fork)
    {state after : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    -- The block takes the state to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The parent payload step succeeds.
    ∃ parented, processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
      -- The resulting registrations agree with the final ones.
      (after.builders gloas).data.map Builder.registration =
        (parented.builders gloas).data.map Builder.registration := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk, withdrawnOk,
    biddedOk, votedFrame, operatedOk, afterFrame, -, -⟩ := processBlock_gloas_steps gloas computed
  have header : headed.builders = parented.builders := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    rfl
  -- After the header, only the withdrawals write builders, and they write only balances.
  have paid := congrArg (Array.map Builder.registration)
    (processWithdrawals_builders_balanceOnly (gloas := gloas) withdrawnOk)
  simp only [Array.map_map, header] at paid
  refine ⟨parented, parentOk, ?_⟩
  rw [afterFrame.builders, processOperations_builders gloas operatedOk, votedFrame.builders,
    processExecutionPayloadBid_builders gloas biddedOk]
  exact paid

/-- From Gloas, a block runs some deposits of builders, then keeps every registration. -/
theorem builderRegistryStep_processBlock
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {state after : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    -- Processing the block on `state` succeeds with the state `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The deposits run at the epoch of `state`.
    BuilderRegistryStep config checks (getCurrentEpoch state) (state.builders gloas).data
      (after.builders gloas).data := by
  obtain ⟨_, parentOk, same⟩ := registrations_processBlock gloas computed
  obtain ⟨deposited, deposits, kept⟩ := builderRegistryStep_processParentExecutionPayload parentOk
  exact ⟨deposited, deposits, same.trans kept⟩

/-- Deposit `i` of the parent registers the key and payout address at builder index `n`. -/
def BuilderReplacement (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) (n : Nat) (new : Builder)
    (i : Nat) (request : BuilderDepositRequest) : Prop :=
  let deposits := ((body.parentExecutionRequests gloas).builderDeposits gloas).data
  -- The position counts all requests, including ignored deposits.
  deposits[i]? = some request ∧
  -- The request supplies the key and the last 20 bytes of its credentials give the address.
  new.pubkey = request.pubkey ∧
  new.executionAddress = credentialAddress request.withdrawalCredentials ∧
  ∃ start before next,
    -- The builder deposits follow settlement and the validator requests.
    ParentBuilderDepositsStart config state gloas body start ∧
    -- The first `i` builder deposits run from that state to `before`.
    (deposits.toList.take i).foldlM (processBuilderDepositRequest config checks · gloas ·) start =
      .ok before ∧
    -- The request succeeds.
    processBuilderDepositRequest config checks before gloas request = .ok next ∧
    -- It registers a new key at this existing position.
    ReplacesBuilder config checks before gloas request n

/-- A changed registration in a block comes from a particular deposit of its parent. -/
theorem builderReplacement_of_processBlock (gloas : .glamsterdam ≤ fork)
    {state after : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {n : Nat} {old new : Builder}
    -- The block succeeds.
    (computed : processBlock config checks engine state block = .ok after)
    -- The position held a builder before the block.
    (read : (state.builders gloas).data[n]? = some old)
    -- It holds the new builder after the block.
    (found : (after.builders gloas).data[n]? = some new)
    -- The two registrations differ.
    (changed : new.registration ≠ old.registration) :
    -- The parent requests give the registering deposit and its position.
    ∃ i request, BuilderReplacement config checks state gloas block.body n new i request := by
  obtain ⟨_, parentOk, same⟩ := registrations_processBlock gloas computed
  have last := congrArg (·[n]?) same.symm
  simp only [Array.getElem?_map, found, Option.map_some] at last
  rcases builderDeposits_processParentExecutionPayload parentOk with rfl |
    ⟨start, deposited, ran, -, builders, folded, kept⟩
  · -- An empty parent cannot change a registration.
    rw [read] at last
    exact absurd (Option.some.inj last).symm changed
  have final := congrArg (·[n]?) kept.symm
  simp only [Array.getElem?_map, last] at final
  rw [← builders] at read
  obtain ⟨i, request, before, next, lookup, earlier, ok, replaces, key, address⟩ :=
    replacesBuilder_of_foldlM_processBuilderDepositRequest folded
      (Array.getElem?_eq_some_iff.mp read).1
      (by simp only [read, Option.map_some, ne_eq, Option.some.injEq]; exact Ne.symm changed) final
  exact ⟨i, request, by simpa using lookup, key, address, start, before, next, ran, earlier,
    ok, replaces⟩

/-- A slot keeps the registry from Gloas on. -/
theorem builders_advanceSlotAcross {before after : ForkedBeaconState preset}
    (gloas : .glamsterdam ≤ before.fork) (later : .glamsterdam ≤ after.fork)
    (computed : advanceSlotAcross config checks before = .ok after) :
    after.state.builders later = before.state.builders gloas := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  obtain rfl := processUpgrades_induction
    (property := fun reached => reached = ⟨before.fork, advanced⟩)
    (fun same ok => absurd ok (upgradeNext_ne_ok_of_glamsterdam_le (by rw [same]; exact gloas)))
    rfl upgraded
  exact advanceSlot_builders gloas advancedOk

/-- From Gloas, a step of a chain runs some deposits of builders, then keeps every registration. -/
theorem ChainStep.builderRegistryStep
    -- One step of a chain, from `before` to `after`.
    {before after : ForkedBeaconState preset} (step : ChainStep config checks before after)
    -- Both states are at Gloas or later, so each has a registry of builders.
    (gloas : .glamsterdam ≤ before.fork) (later : .glamsterdam ≤ after.fork) :
    -- The deposits run at the epoch of `before`.
    BuilderRegistryStep config checks (getCurrentEpoch before.state)
      (before.state.builders gloas).data (after.state.builders later).data := by
  cases step with
  | slot computed =>
    exact ⟨_, .refl, by rw [builders_advanceSlotAcross gloas later computed]⟩
  | block _ _ _ computed =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    exact builderRegistryStep_processBlock gloas run.processedOk

/-! ## Along a chain -/

/-- One step of a chain gives the position of a builder with no balance left to a new builder. -/
def BuilderReplaced (config : Config) (checks : SignatureChecks)
    (first last : ForkedBeaconState preset) (n : Nat) (builder : Builder) : Prop :=
  -- The step leads from a state `before` between `first` and `last` to the next one, `after`.
  ∃ before after, Relation.ReflTransGen (ChainStep config checks) first before ∧
    ChainStep config checks before after ∧
    Relation.ReflTransGen (ChainStep config checks) after last ∧
    -- Position `n` of the registry of `before` still holds the builder, with a balance of 0.
    (∃ gloas withdrawableEpoch, (before.state.builders gloas).data[n]? =
        some { builder with balance := 0, withdrawableEpoch } ∧
      -- With a positive delay of an exit, its withdrawable epoch is at most the epoch of `before`.
      (0 < config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat →
        withdrawableEpoch ≤ getCurrentEpoch before.state)) ∧
    -- Position `n` of the registry of `after` holds a builder `new`.
    ∃ gloas new, (after.state.builders gloas).data[n]? = some new ∧
      -- Its deposit epoch is the epoch of `before`.
      new.depositEpoch = getCurrentEpoch before.state ∧
      -- With at least two slots in an epoch, its key is another one.
      (2 ≤ preset.SLOTS_PER_EPOCH.toNat → new.pubkey ≠ builder.pubkey)

/-- A block replaces a builder at position `n` with a deposit from its parent requests. -/
def BuilderReplacedByDeposit (config : Config) (checks : SignatureChecks)
    (first last : ForkedBeaconState preset) (n : Nat) (builder : Builder) : Prop :=
  ∃ (fork : Fork) (before after : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
      (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
      (validateResult : Bool) (withdrawableEpoch : Epoch) (new : Builder) (i : Nat)
      (request : BuilderDepositRequest),
    -- A signed block takes the chain from `before` to `after`.
    Relation.ReflTransGen (ChainStep config checks) first ⟨fork, before⟩ ∧
    applySignedBlock config checks engine before signed validateResult = .ok after ∧
    Relation.ReflTransGen (ChainStep config checks) ⟨fork, after⟩ last ∧
    -- Before the block the old builder has no balance left.
    (before.builders gloas).data[n]? =
      some { builder with balance := 0, withdrawableEpoch } ∧
    -- With a positive exit delay the old builder was already withdrawable.
    (0 < config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat →
      withdrawableEpoch ≤ getCurrentEpoch before) ∧
    -- The new builder holds the position after the block.
    (after.builders gloas).data[n]? = some new ∧
    -- Its deposit epoch is the epoch of `before`.
    new.depositEpoch = getCurrentEpoch before ∧
    -- With at least two slots in an epoch, its key is another one.
    (2 ≤ preset.SLOTS_PER_EPOCH.toNat → new.pubkey ≠ builder.pubkey) ∧
    -- The request at position `i` registered its key and payout address.
    BuilderReplacement config checks before gloas signed.message.body n new i request

/-- Along a chain from Gloas, a builder keeps its registration until a block deposit replaces it. -/
theorem builder_kept_or_replacedByDeposit_of_chainSteps
    {first last : ForkedBeaconState preset}
    -- The steps connect the two states.
    (chain : Relation.ReflTransGen (ChainStep config checks) first last)
    -- Both states have a builder registry.
    (gloas : .glamsterdam ≤ first.fork) (later : .glamsterdam ≤ last.fork)
    -- The builder at position `n` in the first state.
    {n : Nat} {builder : Builder} (found : (first.state.builders gloas).data[n]? = some builder) :
    -- Either the last state keeps the registration at that position.
    (∃ balance withdrawableEpoch, (last.state.builders later).data[n]? =
      some { builder with balance, withdrawableEpoch }) ∨
    -- Or a block in the chain gives it to a new builder.
    BuilderReplacedByDeposit config checks first last n builder := by
  induction chain with
  | refl => exact .inl ⟨builder.balance, builder.withdrawableEpoch, found⟩
  | @tail middle next chain step ih =>
    have between := Nat.le_trans gloas (fork_le_of_chainSteps chain)
    rcases ih between with ⟨balance, withdrawableEpoch, read⟩ |
      ⟨fork, before, after, since, engine, signed, validate, epoch, new, i, request,
        reached, applied, rest, facts⟩
    · cases step with
      | slot computed =>
        -- No upgrade follows Gloas, so the slot keeps the builder.
        exact .inl ⟨_, _, by rw [builders_advanceSlotAcross between later computed]; exact read⟩
      | block engine signed validate applied =>
        obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
        have registry := builderRegistryStep_processBlock between run.processedOk
        have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp read).1 registry.size_le
        have newRead := Array.getElem?_eq_getElem inside
        by_cases same : (run.processed.builders between).data[n].registration = builder.registration
        · obtain ⟨_, _, kept⟩ := Builder.registration_eq_iff.mp same
          exact .inl ⟨_, _, newRead.trans (congrArg some kept)⟩
        -- The block changes the registration, so its parent deposits identify the replacement.
        obtain ⟨i, request, replacement⟩ :=
          builderReplacement_of_processBlock between run.processedOk read newRead same
        rcases registry.kept_or_joined newRead with ⟨old, oldRead, kept⟩ | ⟨atEpoch, facts⟩
        · cases oldRead.symm.trans read
          exact absurd kept same
        obtain ⟨⟨empty, reached⟩, another⟩ := facts _ read
        have empty : balance = 0 := empty
        subst empty
        exact .inr ⟨_, _, _, between, engine, signed, validate, withdrawableEpoch, _, i, request,
          chain, applied, .refl, read, reached, newRead, atEpoch,
          fun twoSlots => another (getCurrentEpoch_ne_farFuture twoSlots _), replacement⟩
    · exact .inr ⟨fork, before, after, since, engine, signed, validate, epoch, new, i, request,
        reached, applied, rest.tail step, facts⟩

/-- Along a chain, a builder keeps its key and its payout address until a new one replaces it.

Until then, only its balance and its withdrawable epoch change. -/
theorem builder_kept_or_replaced_of_chainSteps
    -- The first and last forked states.
    {first last : ForkedBeaconState preset}
    -- Steps of a chain from `first` to `last`.
    (chain : Relation.ReflTransGen (ChainStep config checks) first last)
    -- Both states are at Gloas or later, so each has a registry of builders.
    (gloas : .glamsterdam ≤ first.fork) (later : .glamsterdam ≤ last.fork)
    -- The builder at position `n` of the first registry.
    {n : Nat} {builder : Builder} (found : (first.state.builders gloas).data[n]? = some builder) :
    -- Either position `n` of the last registry holds it, with some balance and withdrawable epoch.
    (∃ balance withdrawableEpoch, (last.state.builders later).data[n]? =
      some { builder with balance, withdrawableEpoch }) ∨
    -- Or a step of the chain replaced the builder.
    BuilderReplaced config checks first last n builder := by
  refine (builder_kept_or_replacedByDeposit_of_chainSteps chain gloas later found).imp_right ?_
  rintro ⟨fork, before, after, since, engine, signed, validate, epoch, new, _, _, reached,
    applied, rest, read, spent, newRead, atEpoch, another, -⟩
  exact ⟨⟨fork, before⟩, ⟨fork, after⟩, reached, .block engine signed validate applied, rest,
    ⟨since, epoch, read, spent⟩, since, new, newRead, atEpoch, another⟩

/-- Along a chain, the sweep of builders pays a builder at one address until it is replaced.

For a builder already in the first registry, that is its address there.

A block sweeps after the requests of its parent payload, which this theorem leaves out. -/
theorem getBuildersSweepWithdrawals_address_of_chainSteps
    -- The first and last forked states.
    {first last : ForkedBeaconState preset}
    -- Steps of a chain from `first` to `last`.
    (chain : Relation.ReflTransGen (ChainStep config checks) first last)
    -- Both states are at Gloas or later, so each has a registry of builders.
    (gloas : .glamsterdam ≤ first.fork) (later : .glamsterdam ≤ last.fork)
    {start : WithdrawalIndex} {prior swept : Array Withdrawal} {next : WithdrawalIndex}
    {processed : Nat}
    -- The sweep of builders of the last state, after the withdrawals `prior`, gives `swept`.
    (computed : getBuildersSweepWithdrawals last.state later start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    -- A withdrawal of the sweep.
    {withdrawal : Withdrawal} (member : withdrawal ∈ swept) :
    -- It names a builder index, with the builder flag set.
    ∃ index, withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index ∧
      -- The last registry holds a builder at that index.
      (∃ holder, getBuilder last.state later index = .ok holder) ∧
      -- For the builder at that index of the first registry, one of two things holds.
      ∀ builder, (first.state.builders gloas).data[index.toNat]? = some builder →
        -- The withdrawal pays its address, or a step of the chain replaced it.
        withdrawal.address = builder.executionAddress ∨
          BuilderReplaced config checks first last index.toNat builder := by
  obtain ⟨index, holder, named, holderOk, pays⟩ :=
    getBuildersSweepWithdrawals_address computed withdrawal member
  refine ⟨index, named, ⟨holder, holderOk⟩, fun builder found =>
    (builder_kept_or_replaced_of_chainSteps chain gloas later found).imp_left ?_⟩
  rintro ⟨_, _, read⟩
  rw [getBuilder_eq_ok_iff.mp holderOk] at read
  rw [pays, Option.some.inj read]

/-! ## Pending deposits at the Gloas fork -/

section Onboarding

open Cryptography.Bls

/-- Ignore balances, which later deposits for the same key can change. -/
private def forkBuilders (state : BeaconState preset .glamsterdam) : List Builder :=
  (state.builders (by decide)).data.toList.map fun b => { b with balance := 0 }

/-- The fields fixed by the deposit that first registers a builder at the fork. -/
private def forkBuilder (preset : Preset) (d : PendingDeposit) : Builder :=
  { pubkey := d.pubkey
    version := PAYLOAD_BUILDER_VERSION
    executionAddress := credentialAddress d.withdrawalCredentials
    balance := 0
    depositEpoch := computeEpochAtSlot preset d.slot
    withdrawableEpoch := FAR_FUTURE_EPOCH }

/-- A pending deposit that can register the given key. -/
private def registers (config : Config) (checks : SignatureChecks) (key : BLSPubkey)
    (d : PendingDeposit) : Bool :=
  d.pubkey == key && isBuilderWithdrawalCredential d.withdrawalCredentials &&
    (isValidDepositSignature config checks d.pubkey d.withdrawalCredentials d.amount
      d.signature).toOption == some true

/-- At the fork, each key has exactly the registration of its first qualifying deposit, if any. -/
private def FirstRegistrations (config : Config) (checks : SignatureChecks)
    (seen : List PendingDeposit) (state : BeaconState preset .glamsterdam) : Prop :=
  ∀ key, (forkBuilders state).filter (fun b => b.pubkey == key) =
    (seen.find? (registers config checks key)).toList.map (forkBuilder preset)

/-- No builder that joined at the fork can yield its position during the upgrade. -/
private theorem FirstRegistrations.no_reuse {seen : List PendingDeposit}
    {state : BeaconState preset .glamsterdam} (held : FirstRegistrations config checks seen state)
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    ¬ getIndexForNewBuilder state (by decide) < (state.builders (by decide)).data.size := by
  intro inside
  have reuse := isReusableBuilder_of_getIndexForNewBuilder_lt inside
  let b := (state.builders (by decide)).data[getIndexForNewBuilder state (by decide)]
  -- The entry at a proposed position must come from a deposit in the prefix.
  have mem : { b with balance := 0 } ∈
      (forkBuilders state).filter (fun x => x.pubkey == b.pubkey) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b,
      Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩, by simp⟩
  rw [held b.pubkey] at mem
  obtain ⟨d, _, same⟩ := List.mem_map.mp mem
  have far : b.withdrawableEpoch = FAR_FUTURE_EPOCH :=
    congrArg Builder.withdrawableEpoch same.symm
  change isReusableBuilder (getCurrentEpoch state) b = true at reuse
  simp only [isReusableBuilder, Bool.and_eq_true, decide_eq_true_eq, far] at reuse
  have := UInt64.le_iff_toNat_le.mp reuse.1
  have := getCurrentEpoch_succ_lt_farFuture two state
  omega

/-- A key is missing exactly when no deposit so far could register it. -/
private theorem FirstRegistrations.missing {seen : List PendingDeposit}
    {state : BeaconState preset .glamsterdam} (held : FirstRegistrations config checks seen state)
    (key : BLSPubkey) :
    seen.find? (registers config checks key) = none ↔
      findBuilderByPubkey state (by decide) key = none := by
  have empty : (forkBuilders state).filter (fun b => b.pubkey == key) = [] ↔
      key ∉ builderKeys state (by decide) := by
    simp [List.filter_eq_nil_iff, forkBuilders, builderKeys]
  rw [findBuilderByPubkey_eq_none_iff, ← empty, held key]
  cases seen.find? (registers config checks key) <;> simp

/-- A top-up at the fork changes only a balance. -/
private theorem forkBuilders_put_balance {state : BeaconState preset .glamsterdam}
    (index : Fin (state.builders (by decide)).data.size) (balance : Gwei) :
    forkBuilders (state.putBuilder (by decide) index index.isLt
      { (state.builders (by decide)).data[index] with balance }) = forkBuilders state := by
  simp only [forkBuilders, BeaconState.putBuilder, Array.toList_set, List.map_set]
  let bs := forkBuilders state
  have bound : index.val < bs.length := by simp [bs, forkBuilders]
  simpa [bs, forkBuilders] using List.set_getElem_self bound

/-- Processing one more pending deposit preserves the first registration of each key. -/
private theorem FirstRegistrations.step {seen : List PendingDeposit}
    {state after : BeaconState preset .glamsterdam} {kept kept' : Array PendingDeposit}
    {keys : List BLSPubkey} {d : PendingDeposit}
    -- The current epoch cannot reach the far future epoch.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The registry agrees with the deposits processed so far.
    (held : FirstRegistrations config checks seen state)
    -- The upgrade processes the next deposit.
    (step : onboardDeposit config checks keys (state, kept) d = .ok (after, kept')) :
    -- The registry now agrees with the extended prefix.
    FirstRegistrations config checks (seen ++ [d]) after := by
  intro key
  rw [List.find?_append]
  dsimp only [onboardDeposit] at step
  split at step
  · rename_i plain
    cases step
    simpa [registers, plain] using held key
  rename_i isBuilder
  have credential : isBuilderWithdrawalCredential d.withdrawalCredentials = true := by
    simpa using isBuilder
  split at step
  · -- A known key already has a first deposit, even if this top-up would pass the check.
    rename_i index found
    obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    obtain ⟨balance, _, step⟩ := bind_ok_iff.mp step
    cases step
    rw [forkBuilders_put_balance index balance, held key]
    by_cases same : d.pubkey = key
    · subst key
      cases read : seen.find? (registers config checks d.pubkey) with
      | none =>
        rw [(held.missing _).mp read] at found
        contradiction
      | some => rfl
    · simp [registers, same]
  · rename_i unknown
    obtain ⟨accepted, checked, step⟩ := bind_ok_iff.mp step
    split at step
    · rename_i yes
      subst accepted
      obtain ⟨added, joined, step⟩ := bind_ok_iff.mp step
      cases step
      unfold addBuilderToRegistry at joined
      obtain ⟨_, _, joined⟩ := bind_ok_iff.mp joined
      -- No earlier builder can be replaced, even one with balance zero.
      simp only [held.no_reuse two, ↓reduceDIte] at joined
      cases joined
      simp only [forkBuilders, Array.toList_push, List.map_append, List.map_singleton,
        List.filter_append]
      have earlier := held key
      unfold forkBuilders at earlier
      rw [earlier]
      by_cases same : d.pubkey = key
      · subst key
        have absent := (held.missing _).mpr unknown
        simp [absent, registers, credential, checked, Except.toOption, forkBuilder]
      · simp [registers, same]
    · rename_i no
      have rejected : accepted = false := by simpa using no
      -- Keeping or dropping a rejected deposit leaves the registry unchanged.
      have unchanged : after = state := by
        split at step
        · cases step
          rfl
        obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
        split at step <;> cases step <;> rfl
      subst after
      simpa [registers, checked, rejected, Except.toOption] using held key

/-- After a batch the registry agrees with the whole prefix, including the batch. -/
private theorem FirstRegistrations.fold {deposits seen : List PendingDeposit}
    {state after : BeaconState preset .glamsterdam} {kept kept' : Array PendingDeposit}
    {keys : List BLSPubkey}
    -- The far future epoch is out of reach.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The registry agrees with the deposits before the batch.
    (held : FirstRegistrations config checks seen state)
    -- The upgrade processes the batch in order.
    (folded : deposits.foldlM (onboardDeposit config checks keys) (state, kept) =
      .ok (after, kept')) :
    -- Each key still takes its first qualifying deposit.
    FirstRegistrations config checks (seen ++ deposits) after := by
  induction deposits generalizing seen state kept with
  | nil =>
    cases folded
    simpa using held
  | cons d rest ih =>
    rw [List.foldlM_cons] at folded
    obtain ⟨⟨middle, saved⟩, step, restOk⟩ := bind_ok_iff.mp folded
    simpa using ih (held.step two step) restOk

/-- At the Gloas fork, the first qualifying pending deposit fixes all but a builder's balance. -/
theorem upgradeToGloas_builder_registration {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    -- Each epoch has at least two slots, so no builder added at the fork loses its position.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The upgrade succeeds.
    (computed : upgradeToGloas config checks pre = .ok after)
    -- The builder key to look up.
    (key : BLSPubkey) :
    -- A later deposit can change the balance, so erase only that field.
    let builders := (after.builders (by decide)).data.toList.map fun b => { b with balance := 0 }
    -- Find the first deposit for this key with builder credentials and an accepted signature.
    let first := (pre.pendingDeposits (by decide)).data.toList.find? fun d =>
      d.pubkey == key && isBuilderWithdrawalCredential d.withdrawalCredentials &&
        (isValidDepositSignature config checks d.pubkey d.withdrawalCredentials d.amount
          d.signature).toOption == some true
    -- No such deposit means no builder, and otherwise exactly one builder has the key.
    builders.filter (fun b => b.pubkey == key) =
      first.toList.map fun d =>
        -- The first deposit supplies the address and the slot that fixes the deposit epoch.
        { pubkey := d.pubkey
          version := PAYLOAD_BUILDER_VERSION
          executionAddress := credentialAddress d.withdrawalCredentials
          balance := 0
          depositEpoch := computeEpochAtSlot preset d.slot
          withdrawableEpoch := FAR_FUTURE_EPOCH } := by
  simp only [upgradeToGloas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨root, _, window, _, onboarded⟩ := computed
  unfold onboardBuildersFromPendingDeposits at onboarded
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp onboarded
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  -- The registry starts empty, and the upgrade carries over the entire pending queue.
  have empty : FirstRegistrations config checks []
      { upgradeGloasFields config pre root with ptcWindow := fun _ => window } := by
    intro _
    rfl
  exact empty.fold two foldedOk key

end Onboarding

section KeyBalance

/-! ## What a block credits and debits to each builder key -/

open Cryptography.Bls

/-- Balance contribution of one builder row to a given key. -/
private def builderKeyBalance (key : BLSPubkey) (builder : Builder) : Nat :=
  if builder.pubkey = key then builder.balance.toNat else 0

/-- Total balance held across all registry rows for a given key. -/
private def builderKeyBalanceSum (key : BLSPubkey) (builders : Array Builder) : Nat :=
  (builders.toList.map (builderKeyBalance key)).sum

/-- One deposit write modifies a single row and only displaces a zero balance. -/
private def BuilderDepositWrite (before after : Array Builder) (key : BLSPubkey)
    (amount : Nat) (valid : Prop) : Prop :=
  ∃ (index : Nat) (builder : Builder), after[index]? = some builder ∧ builder.pubkey = key ∧
    amount ≤ builder.balance.toNat ∧
    ((before[index]?).map Builder.pubkey = some key ∨ valid) ∧
    (∀ old : Builder, before[index]? = some old → 0 < old.balance.toNat → old.pubkey = key) ∧
    (∀ other, index ≠ other → after[other]? = before[other]?) ∧
    ∀ target, builderKeyBalanceSum target after =
      builderKeyBalanceSum target before + if key = target then amount else 0

/-- Updating one registry row satisfies the single-row deposit write specification. -/
private theorem builderDepositWrite_set {builders : Array Builder} {index amount : Nat}
    {key : BLSPubkey} {valid : Prop} {builder : Builder}
    (inside : index < builders.size) (sameKey : builder.pubkey = key)
    (old : builders[index].pubkey = key ∨ builders[index].balance = 0 ∧ valid)
    (added : builder.balance.toNat = builders[index].balance.toNat + amount) :
    BuilderDepositWrite builders (builders.set index builder) key amount valid := by
  refine ⟨index, builder, Array.getElem?_set_self inside, sameKey, by omega, ?_, ?_,
    fun _ ne => Array.getElem?_set_ne inside ne, fun target => ?_⟩
  · rw [Array.getElem?_eq_getElem inside, Option.map_some]
    exact old.imp (congrArg some) And.right
  · simp only [Array.getElem?_eq_getElem inside, Option.some.injEq]
    rintro _ rfl pos
    exact old.resolve_right fun zero => by simp [zero.1] at pos
  · have sumEq := sum_set_add (l := builders.toList.map (builderKeyBalance target))
      (i := index) (by simpa using inside) (builderKeyBalance target builder)
    simp only [List.getElem_map, Array.getElem_toList] at sumEq
    simp only [builderKeyBalanceSum, Array.toList_set, List.map_set]
    have delta : builderKeyBalance target builder =
        builderKeyBalance target builders[index] + if key = target then amount else 0 := by
      rcases old with eq | ⟨zero, -⟩
      · by_cases same : key = target <;> simp [builderKeyBalance, sameKey, eq, added, same]
      · simp [builderKeyBalance, sameKey, added, zero]
    omega

/-- Processing a builder-prefixed deposit either leaves an absent key unchanged or writes a row. -/
private theorem processBuilderDepositRequest_write {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {request : BuilderDepositRequest}
    -- The request carries the builder withdrawal prefix.
    (cred : isBuilderWithdrawalCredential request.withdrawalCredentials = true)
    -- Processing the deposit request succeeds.
    (ok : processBuilderDepositRequest config checks state gloas request = .ok after) :
    -- Outcome of the signature check, if it succeeds.
    let sig := (isValidBuilderDepositSignature config checks request).toOption
    -- Either an absent key with an unaccepted signature leaves the state unchanged.
    (after = state ∧ request.pubkey ∉ builderKeys state gloas ∧ sig ≠ some true) ∨
      -- Or one registry row receives the deposit amount.
      BuilderDepositWrite (state.builders gloas).data (after.builders gloas).data
        request.pubkey request.amount.toNat (sig = some true) := by
  unfold processBuilderDepositRequest at ok
  simp only [cred, Bool.true_eq_false, ↓reduceIte] at ok
  cases found : findBuilderByPubkey state gloas request.pubkey with
  | some index =>
    simp only [found, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, -, rest⟩ := ok
    have hit := beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp found).1
    split at rest <;>
    · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
        pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, -, balance, balanceOk, rfl⟩ := rest
      exact .inr (builderDepositWrite_set index.isLt hit (.inl hit)
        (addChecked_ok_iff.mp balanceOk).2)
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
        have zero := isReusableBuilder_of_getIndexForNewBuilder_lt inside
        simp only [isReusableBuilder, Bool.and_eq_true, beq_iff_eq] at zero
        exact builderDepositWrite_set inside rfl (.inr ⟨zero.2, valid⟩) (by simp [zero.2])
      · cases rest
        refine ⟨(state.builders gloas).data.size, _, Array.getElem?_push_size, rfl, Nat.le_refl _,
          .inr valid, ?_, fun other ne => ?_, fun target => ?_⟩
        · simp
        · simp [Array.getElem?_push, Ne.symm ne]
        · simp [builderKeyBalanceSum, builderKeyBalance]

/-- Total amount of parent builder deposits credited to a key given start and end key lists. -/
private def creditedBuilderDeposits (config : Config) (checks : SignatureChecks)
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

/-- Positive balances protect their indices against reuse, and the credited suffix gives the sum. -/
private theorem foldlM_processBuilderDepositRequest_keyBalance {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} (key : BLSPubkey)
    {requests : List BuilderDepositRequest}
    -- Every builder-prefixed deposit in the list has a positive amount.
    (pos : ∀ d ∈ requests, isBuilderWithdrawalCredential d.withdrawalCredentials = true →
      0 < d.amount.toNat)
    -- Processing all requests in order takes `state` to `after`.
    (ok : requests.foldlM (processBuilderDepositRequest config checks · gloas ·) state =
      .ok after) :
    -- Positive opening balances protect their registry indices against reuse.
    (∀ (index : Nat) (builder : Builder), (state.builders gloas).data[index]? = some builder →
      0 < builder.balance.toNat → (builderKeys after gloas)[index]? = some builder.pubkey) ∧
    -- The closing balance sum for `key` adds the credited deposit suffix.
    builderKeyBalanceSum key (after.builders gloas).data =
      builderKeyBalanceSum key (state.builders gloas).data +
        creditedBuilderDeposits config checks key (builderKeys state gloas)
          (builderKeys after gloas) requests := by
  induction requests generalizing state with
  | nil =>
    cases ok
    exact ⟨fun index builder found _ => by rw [builderKeys_getElem?, found]; rfl,
      by simp [creditedBuilderDeposits]⟩
  | cons d rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, step, restOk⟩ := ok
    obtain ⟨pins, sumEq⟩ := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha)) restOk
    cases cred : isBuilderWithdrawalCredential d.withdrawalCredentials
    · have eq := processBuilderDepositRequest_of_not_builder (config := config) (checks := checks)
        (state := state) (gloas := gloas) cred
      cases Except.ok.inj (step.symm.trans eq)
      exact ⟨pins, by simpa [creditedBuilderDeposits, cred] using sumEq⟩
    rcases processBuilderDepositRequest_write cred step with ⟨eq, absent, bad⟩ | write
    · subst middle
      refine ⟨pins, ?_⟩
      by_cases same : d.pubkey = key
      · rw [same] at absent
        have lost : (key, key) ∉ (builderKeys state gloas).zip (builderKeys after gloas) :=
          fun mem => absent (List.of_mem_zip mem).1
        simpa [creditedBuilderDeposits, cred, same, lost, List.dropWhile_cons, bad] using sumEq
      · simpa [creditedBuilderDeposits, cred, same] using sumEq
    obtain ⟨index, builder, atRow, sameKey, enough, old, kept, other, delta⟩ := write
    have lasts : (builderKeys after gloas)[index]? = some d.pubkey := by
      rw [← sameKey]
      exact pins index builder atRow
        (Nat.lt_of_lt_of_le (pos d List.mem_cons_self cred) enough)
    refine ⟨?_, ?_⟩
    · intro j oldBuilder found positive
      by_cases sameIdx : index = j
      · subst j
        rw [kept oldBuilder found positive, lasts]
      · exact pins j oldBuilder ((other j sameIdx).trans found) positive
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
        simp [creditedBuilderDeposits, cred, same, start, tail]
      · simp [creditedBuilderDeposits, cred, same, tail, valid]
    · have sameZip : ((key, key) ∈ (builderKeys middle gloas).zip (builderKeys after gloas)) ↔
          ((key, key) ∈ (builderKeys state gloas).zip (builderKeys after gloas)) := by
        simp only [List.mem_iff_getElem?, List.getElem?_zip_eq_some]
        apply exists_congr
        intro j
        by_cases sameIdx : index = j
        · subst j
          simp [lasts, same]
        · rw [builderKeys_getElem? middle, builderKeys_getElem? state, other j sameIdx]
      simp [creditedBuilderDeposits, cred, same, sameZip]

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
    -- Every builder-prefixed parent deposit has a positive amount.
    (pos : ∀ d ∈ ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList,
      isBuilderWithdrawalCredential d.withdrawalCredentials = true → 0 < d.amount.toNat) :
    -- The closing balance sum for `key` adds the credited parent deposit suffix.
    builderKeyBalanceSum key (after.builders gloas).data =
      builderKeyBalanceSum key (state.builders gloas).data +
        creditedBuilderDeposits config checks key (builderKeys state gloas)
          (builderKeys after gloas)
          ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList := by
  rcases processParentExecutionPayload_ok ok with ⟨-, empty, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, settle, dep, wd, cons, add, exit, -, rfl⟩
  · simp [creditedBuilderDeposits, (ExecutionRequests.isEmpty_iff.mp empty).2.2.2.1]
  have before := (builderFrame_validatorRequests dep wd cons).builders.trans
    (settleParentPayment_builders settle)
  obtain ⟨keys, bal⟩ := foldlM_processBuilderExitRequest_keyBalance key exit
  have sumEq := (foldlM_processBuilderDepositRequest_keyBalance key pos add).2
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
    -- Builder debt has already been settled before withdrawals.
    (settled : BuilderDebtSettled state gloas)
    -- Validator indices fit below the builder flag.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- Builder indices fit below the builder flag.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- Processing withdrawals succeeds.
    (ok : processWithdrawals state capella payload = .ok after) :
    -- The builder key list stays unchanged.
    builderKeys after gloas = builderKeys state gloas ∧
      -- Closing balances plus tagged withdrawals equal opening balances for `key`.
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

/-- For every builder key, a block's withdrawals and credited deposits account for its balance.

All matching parent deposits count when one index holds the key before and after the block.

Otherwise they count from the first one with an accepted signature, which registers the key.

The test reads the state after the block, so it checks a run but does not predict one. -/
theorem processBlock_builderKeyBalance_eq {gloas : .glamsterdam ≤ fork}
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Processing the block takes `state` to `after`.
    (ok : processBlock config checks engine state block = .ok after)
    -- The builder debt invariant holds at the start, so no builder withdrawal is cut short.
    (debt : BuilderDebtCovered state gloas)
    -- Assumed: the final validator registry has at most 2^40 entries.
    --
    -- The transition does not bound it, and an index at the flag would read as a builder's.
    --
    -- The flag `2^40`: Gloas beacon chain specification, §Constants, Index flags.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- Assumed: the final builder registry has at most 2^40 entries, so each index fits too.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- Assumed: each parent builder deposit with the builder prefix has a positive amount.
    --
    -- The consensus layer does not check it.
    --
    -- The deposit contract rejects an amount below 1 ETH: EIP-8282, §Deposit requests.
    (positive :
      ∀ d ∈ ((block.body.parentExecutionRequests gloas).builderDeposits gloas).data.toList,
      isBuilderWithdrawalCredential d.withdrawalCredentials = true → 0 < d.amount.toNat)
    -- Any builder key, whether unique, absent or, outside a run, repeated.
    (key : BLSPubkey) :
    -- The parent builder deposits of the block in order.
    let raw := ((block.body.parentExecutionRequests gloas).builderDeposits gloas).data.toList
    -- Those carrying the builder prefix and naming `key`.
    let matching := raw.filter fun d =>
      isBuilderWithdrawalCredential d.withdrawalCredentials && (d.pubkey == key)
    -- All matching deposits count if `key` keeps an index; else from the first valid signature.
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
    -- Closing balances plus tagged debits equal opening balances plus credited deposits.
    ((after.builders gloas).data.toList.zipIdx.map fun entry =>
      if entry.1.pubkey = key then
        entry.1.balance.toNat +
          withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex entry.2.toUInt64)
      else 0).sum =
      ((state.builders gloas).data.toList.map fun builder =>
        if builder.pubkey = key then builder.balance.toNat else 0).sum +
        (credited.map (·.amount.toNat)).sum := by
  obtain ⟨p, h, w, _, _, _, payload, par, head, wd, bid, vote, ops, sync, grows, size⟩ :=
    processBlock_gloas_steps gloas ok
  have final : after.builders = w.builders :=
    sync.builders.trans ((processOperations_builders gloas ops).trans
      (vote.builders.trans (processExecutionPayloadBid_builders gloas bid)))
  have recorded : after.payloadExpectedWithdrawals = w.payloadExpectedWithdrawals := by
    obtain ⟨_, _, _, other, hp, hh, hw, -, -, recd⟩ :=
      payloadExpectedWithdrawals_processBlock gloas ok
    cases Except.ok.inj (hp.symm.trans par)
    cases Except.ok.inj (hh.symm.trans head)
    rw [Until.eq_of_not_lt (Nat.not_lt_of_ge gloas) other payload] at hw
    cases Except.ok.inj (hw.symm.trans wd)
    exact recd
  have header : h.builders = p.builders ∧
      h.latestExecutionPayloadBid = state.latestExecutionPayloadBid := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq head
    exact ⟨rfl, (payloadInputs_processParentExecutionPayload par).latestExecutionPayloadBid⟩
  have full : isParentBlockFull h gloas = true ↔
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash := by
    obtain ⟨-, -, -, -, hash, -⟩ := checkExecutionPayloadBid_ok_iff.mp
      (processExecutionPayloadBid_ok bid).1
    rw [isParentBlockFull, beq_iff_eq, hash, (payloadInputs_processWithdrawals wd).latestBlockHash,
      header.2]
  obtain ⟨keys, paid⟩ := processWithdrawals_builderKeyBalance key (debt.headed par head).1
    (Nat.le_trans grows validatorsFit) (size ▸ buildersFit) wd
  have sumEq := processParentExecutionPayload_builderKeyBalance key par positive
  unfold builderKeys at keys sumEq
  rw [header.1] at keys paid
  simp only [full, ← recorded, ← final] at paid keys
  rw [← keys] at sumEq
  exact paid.trans sumEq

end KeyBalance

end EthLib.Consensus
