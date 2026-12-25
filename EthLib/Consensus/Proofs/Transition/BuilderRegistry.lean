module

public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock

/-!
# Proofs: a builder keeps its key and its payout address until a new builder replaces it

The payout address of a builder receives the balance that is left once it has exited.

[EIP-8282] lets anybody top up a builder, and promises that a top-up never changes this address.

From Gloas, a block runs deposits of builders, then writes only balances and withdrawable epochs.

These proofs stop before PQ, where a new key needs no signature and the upgrade rewrites builders.

A deposit of a new builder replaces a builder only once its balance is 0.

With at least two slots in an epoch, the new builder has another key.

[EIP-8282]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#one-request-for-deposits-and-top-ups
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## What a deposit does to the registry -/

/-- The registration of a builder: all of it but its balance and its withdrawable epoch. -/
def Builder.registration (builder : Builder) : Builder :=
  { builder with balance := 0, withdrawableEpoch := 0 }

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

/-- Before PQ, a builder deposit request is at most one deposit on the builders of the registry.

From PQ a new key needs no signature, and a legacy one starts to exit at once. -/
theorem builderDepositStep_processBuilderDepositRequest {state after : BeaconState preset fork}
    -- The fork is Glamsterdam or later.
    {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    -- The fork is before PQ.
    (beforePq : fork < .pq)
    -- The request takes `state` to `after`.
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    -- The builders of `after` are those of `state`, or one deposit on them.
    Relation.ReflGen (BuilderDepositStep config checks (getCurrentEpoch state))
      (state.builders gloas).data (after.builders gloas).data := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact .refl
  -- Before PQ the deposit names its key as it is, and a new key needs a valid signature.
  have early : ¬ .pq ≤ fork := Nat.not_le_of_lt beforePq
  unfold applyBuilderDeposit at computed
  simp only [depositRegistryKey_of_lt_pq beforePq, early, ↓reduceIte, false_and,
    bind_pure] at computed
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

/-- Before PQ, the payload of the parent runs some deposits of builders, then keeps registrations.
-/
theorem builderRegistryStep_processParentExecutionPayload {state after : BeaconState preset fork}
    -- The fork is Glamsterdam or later.
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    -- The fork is before PQ.
    (beforePq : fork < .pq)
    -- The payload of the parent takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The builders of `after` follow from those of `state` by one step of the registry.
    BuilderRegistryStep config checks (getCurrentEpoch state) (state.builders gloas).data
      (after.builders gloas).data := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, consolidated, deposited, exited, _, _, _, _, settledOk, depositsOk,
      withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact ⟨_, .refl, rfl⟩
  -- The payment and the requests of validators keep the slot and the builders.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have start : consolidated.slot = state.slot ∧ consolidated.builders = state.builders := by
    rw [frame.slot, frame.builders, settleParentPayment_eq settledOk]
    exact ⟨rfl, rfl⟩
  -- The deposits of builders all run at the slot of the block.
  have deposits := foldlM_ok_invariant (fun s => s.slot = state.slot ∧
      Relation.ReflTransGen (BuilderDepositStep config checks (getCurrentEpoch state))
        (state.builders gloas).data (s.builders gloas).data)
    (fun _ _ _ held ok => by
      have more := (builderDepositStep_processBuilderDepositRequest beforePq ok).to_reflTransGen
      rw [getCurrentEpoch, held.1] at more
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact ⟨held.1, held.2.trans more⟩)
    ⟨start.1, by rw [start.2]⟩ buildersOk
  -- The registrations of keys and the voluntary exits of validators keep the builders.
  have voluntary := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest requestedOk
  refine ⟨_, deposits.2, ?_⟩
  rw [voluntary.builders]
  exact foldlM_ok_invariant (fun s => (s.builders gloas).data.map
      Builder.registration = (deposited.builders gloas).data.map Builder.registration)
    (fun _ _ _ held ok => (map_registration_processBuilderExitRequest ok).trans held) rfl
    exitsOk

/-- From Gloas to PQ, a block runs some deposits of builders, then keeps every registration. -/
theorem builderRegistryStep_processBlock
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The fork is before PQ.
    (beforePq : fork < .pq)
    {state after : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    -- Processing the block on `state` succeeds with the state `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The deposits run at the epoch of `state`.
    BuilderRegistryStep config checks (getCurrentEpoch state) (state.builders gloas).data
      (after.builders gloas).data := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk, withdrawnOk,
    biddedOk, votedFrame, operatedOk, afterFrame, -, -⟩ := processBlock_gloas_steps gloas computed
  obtain ⟨deposited, deposits, kept⟩ :=
    builderRegistryStep_processParentExecutionPayload beforePq parentOk
  have header : headed.builders = parented.builders := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    rfl
  -- After the header, only the withdrawals write builders, and they write only balances.
  have paid := congrArg (Array.map Builder.registration)
    (processWithdrawals_builders_balanceOnly (gloas := gloas) withdrawnOk)
  simp only [Array.map_map, header] at paid
  refine ⟨deposited, deposits, Eq.trans ?_ kept⟩
  rw [afterFrame.builders, processOperations_builders gloas operatedOk, votedFrame.builders,
    processExecutionPayloadBid_builders gloas biddedOk]
  exact paid

/-- An upgrade from Gloas to a fork before PQ keeps the builders. -/
private theorem upgradeNext_builders_of_lt_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeNext config checks pre = .ok post)
    -- Both forks are Gloas or later.
    (early : .glamsterdam ≤ pre.fork) (late : .glamsterdam ≤ post.val.fork)
    -- The fork of `post` is before PQ.
    (beforePq : post.val.fork < .pq) :
    -- The builders are the same.
    (post.val.state.builders late).data = (pre.state.builders early).data := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- Only Heze follows Gloas before PQ, and its upgrade carries the builders.
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  -- The upgrade from Heze reaches PQ.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    dsimp only at beforePq
    exact absurd beforePq (by decide)
  all_goals first
    | (dsimp only at early; exact absurd early (by decide))
    | (simp only [upgradeNext] at computed; cases computed)

/-- The upgrades due at a slot keep the builders, from Gloas to a fork before PQ. -/
theorem processUpgrades_builders_of_lt_pq {forked after : ForkedBeaconState preset}
    -- The upgrades take `forked` to `after`.
    (computed : processUpgrades config checks forked = .ok after)
    -- Both forks are Gloas or later.
    (early : .glamsterdam ≤ forked.fork) (late : .glamsterdam ≤ after.fork)
    -- The fork of `after` is before PQ.
    (beforePq : after.fork < .pq) :
    -- The builders are the same.
    (after.state.builders late).data = (forked.state.builders early).data := by
  obtain ⟨_, same⟩ := processUpgrades_induction
    (property := fun upgraded : ForkedBeaconState preset =>
      ∃ since : .glamsterdam ≤ upgraded.fork, upgraded.fork < .pq →
        (upgraded.state.builders since).data = (forked.state.builders early).data)
    (fun {_ post} ⟨since, same⟩ stepOk =>
      ⟨Nat.le_trans since (Nat.le_of_lt post.property), fun below =>
        (upgradeNext_builders_of_lt_pq stepOk since _ below).trans
          (same (Nat.lt_trans post.property below))⟩) ⟨early, fun _ => rfl⟩ computed
  exact same beforePq

/-- From Gloas to PQ, a step of a chain runs some deposits of builders, then keeps registrations.
-/
theorem ChainStep.builderRegistryStep
    -- One step of a chain, from `before` to `after`.
    {before after : ForkedBeaconState preset} (step : ChainStep config checks before after)
    -- Both states are at Gloas or later, so each has a registry of builders.
    (gloas : .glamsterdam ≤ before.fork) (later : .glamsterdam ≤ after.fork)
    -- The state `after` is before PQ.
    (beforePq : after.fork < .pq) :
    -- The deposits run at the epoch of `before`.
    BuilderRegistryStep config checks (getCurrentEpoch before.state)
      (before.state.builders gloas).data (after.state.builders later).data := by
  cases step with
  | slot computed =>
    -- A slot keeps the builders, and so do the upgrades before PQ.
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine ⟨_, .refl, ?_⟩
    rw [processUpgrades_builders_of_lt_pq (forked := ⟨before.fork, advanced⟩) upgraded gloas later
      beforePq, advanceSlot_builders gloas advancedOk]
  | block _ _ _ computed =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    exact builderRegistryStep_processBlock gloas beforePq run.processedOk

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

/-- Along a chain, a builder keeps its key and its payout address until a new one replaces it.

Until then, only its balance and its withdrawable epoch change, up to a last state before PQ. -/
theorem builder_kept_or_replaced_of_chainSteps
    -- The first and last forked states.
    {first last : ForkedBeaconState preset}
    -- Steps of a chain from `first` to `last`.
    (chain : Relation.ReflTransGen (ChainStep config checks) first last)
    -- Both states are at Gloas or later, so each has a registry of builders.
    (gloas : .glamsterdam ≤ first.fork) (later : .glamsterdam ≤ last.fork)
    -- The last state is before PQ.
    (beforePq : last.fork < .pq)
    -- The builder at position `n` of the first registry.
    {n : Nat} {builder : Builder} (found : (first.state.builders gloas).data[n]? = some builder) :
    -- Either position `n` of the last registry holds it, with some balance and withdrawable epoch.
    (∃ balance withdrawableEpoch, (last.state.builders later).data[n]? =
      some { builder with balance, withdrawableEpoch }) ∨
    -- Or a step of the chain replaced the builder.
    BuilderReplaced config checks first last n builder := by
  induction chain with
  | refl => exact .inl ⟨builder.balance, builder.withdrawableEpoch, found⟩
  | @tail _ next chain step ih =>
    have between := Nat.le_trans gloas (fork_le_of_chainSteps chain)
    have nextBeforePq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps (.single step)) beforePq
    rcases ih between nextBeforePq with ⟨balance, withdrawableEpoch, read⟩ |
      ⟨before, after, reached, replaced, rest, spent, joined⟩
    · have registry := step.builderRegistryStep between later beforePq
      have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp read).1 registry.size_le
      obtain ⟨new, newRead⟩ : ∃ new, (next.state.builders later).data[n]? = some new :=
        ⟨_, Array.getElem?_eq_getElem inside⟩
      rcases registry.kept_or_joined newRead with ⟨old, oldRead, kept⟩ | ⟨atEpoch, facts⟩
      · cases oldRead.symm.trans read
        obtain ⟨_, _, rfl⟩ := Builder.registration_eq_iff.mp kept
        exact .inl ⟨_, _, newRead⟩
      · obtain ⟨⟨empty, reached⟩, another⟩ := facts _ read
        have empty : balance = 0 := empty
        subst empty
        exact .inr ⟨_, _, chain, step, .refl, ⟨between, withdrawableEpoch, read, reached⟩, later,
          new, newRead, atEpoch, fun twoSlots => another (getCurrentEpoch_ne_farFuture twoSlots _)⟩
    · exact .inr ⟨before, after, reached, replaced, rest.tail step, spent, joined⟩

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
    -- The last state is before PQ.
    (beforePq : last.fork < .pq)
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
    (builder_kept_or_replaced_of_chainSteps chain gloas later beforePq found).imp_left ?_⟩
  rintro ⟨_, _, read⟩
  rw [getBuilder_eq_ok_iff.mp holderOk] at read
  rw [pays, Option.some.inj read]

end EthLib.Consensus
