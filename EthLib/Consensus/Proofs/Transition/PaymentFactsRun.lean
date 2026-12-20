module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsPq
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: the facts on the payments, and chains that pay, across forks

Each step of a chain keeps the facts on the payments, through the upgrades to Gloas, Heze and PQ.

So each queued builder withdrawal of a state of a run from genesis names a builder.

From Gloas, chain steps are runs of slots and blocks that pay, across the upgrade to Heze.

So along a chain through the end of an epoch, each payment at its quorum is paid exactly once.

[EIP-7732] adds the builders, their bids and their payments.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The registry of builders across forks -/

/-- An upgrade from Gloas on keeps the number of builders. -/
private theorem upgradeNext_builders_size {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post)
    (early : .glamsterdam ≤ pre.fork) (late : .glamsterdam ≤ post.val.fork) :
    (post.val.state.builders late).data.size = (pre.state.builders early).data.size := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- Only Heze follows Gloas, and its upgrade carries the builders.
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  -- PQ follows Heze, and its upgrade maps each builder to one builder.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    exact Array.size_map ..
  all_goals first
    | (dsimp only at early; exact absurd early (by decide))
    | (simp only [upgradeNext] at computed; cases computed)

/-- The upgrades due at a slot keep the number of builders, from Gloas on. -/
theorem processUpgrades_builders_size {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    (early : .glamsterdam ≤ forked.fork) (late : .glamsterdam ≤ after.fork) :
    (after.state.builders late).data.size = (forked.state.builders early).data.size := by
  obtain ⟨_, same⟩ := processUpgrades_induction
    (property := fun upgraded : ForkedBeaconState preset =>
      ∃ since : .glamsterdam ≤ upgraded.fork,
        (upgraded.state.builders since).data.size = (forked.state.builders early).data.size)
    (fun {_ post} ⟨since, same⟩ stepOk =>
      ⟨Nat.le_trans since (Nat.le_of_lt post.property),
        (upgradeNext_builders_size stepOk since _).trans same⟩) ⟨early, rfl⟩ computed
  exact same

/-- One step of a chain never shrinks the registry of builders, across forks. -/
theorem ChainStep.buildersGrowAcross {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after)
    (early : .glamsterdam ≤ forked.fork) (late : .glamsterdam ≤ after.fork) :
    (forked.state.builders early).data.size ≤ (after.state.builders late).data.size := by
  cases step with
  | slot computed =>
    -- A slot keeps the builders, and so do the upgrades due at the slot it reaches.
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    rw [processUpgrades_builders_size (forked := ⟨forked.fork, advanced⟩) upgraded early late,
      advanceSlot_builders early advancedOk]
  | block engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    exact processBlock_buildersGrow early run.processedOk

/-! ## The facts on the payments across forks -/

/-- From Gloas, the facts on the payments; before Gloas there is nothing to state. -/
def ForkedPaymentFacts (forked : ForkedBeaconState preset) : Prop :=
  ∀ gloas : .glamsterdam ≤ forked.fork, PaymentFacts forked.state gloas

/-- With a positive quorum, an upgrade keeps the facts on the payments, from Gloas. -/
theorem upgradeNext_paymentFacts (positive : preset.PaymentQuorumPositive)
    {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : ForkedPaymentFacts pre) (computed : upgradeNext config checks pre = .ok post) :
    ForkedPaymentFacts post.val := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- The upgrade to Gloas starts the facts, and those to Heze and to PQ keep them.
  all_goals first
    | (subst computed; intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | (intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
        | exact fun _ => paymentFacts_upgradeToGloas upgraded
        | exact fun _ => (holds (by dsimp only; decide)).upgradeToHeze upgraded
        | exact fun _ => (holds (by dsimp only; decide)).upgradeToPq positive upgraded)

/-- With a positive quorum, the upgrades due at a slot keep the facts on the payments. -/
theorem ForkedPaymentFacts.processUpgrades (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} (holds : ForkedPaymentFacts forked)
    (computed : Consensus.processUpgrades config checks forked = .ok after) :
    ForkedPaymentFacts after :=
  processUpgrades_induction (fun held stepOk => upgradeNext_paymentFacts positive held stepOk)
    holds computed

/-- With a positive quorum, one slot keeps the facts on the payments, with its upgrades. -/
theorem ForkedPaymentFacts.advanceSlotAcross (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} (holds : ForkedPaymentFacts forked)
    (computed : Consensus.advanceSlotAcross config checks forked = .ok after) :
    ForkedPaymentFacts after := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  exact ForkedPaymentFacts.processUpgrades (forked := ⟨forked.fork, advanced⟩) positive
    (fun gloas => (holds gloas).advanceSlot positive advancedOk) upgraded

/-- One step of a chain keeps the facts on the payments, across forks.

The preset needs a positive payment quorum and at least two slots in an epoch.

From Gloas, each registry must hold at most 2^40 entries after the step. -/
theorem ForkedPaymentFacts.chainStep (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {forked after : ForkedBeaconState preset}
    (holds : ForkedPaymentFacts forked) (step : ChainStep config checks forked after)
    (validatorsFit : .glamsterdam ≤ after.fork → after.state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : ∀ gloas : .glamsterdam ≤ after.fork,
      (after.state.builders gloas).data.size ≤ 2 ^ 40) :
    ForkedPaymentFacts after := by
  cases step with
  | slot computed => exact holds.advanceSlotAcross positive computed
  | block engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    exact fun gloas => (holds gloas).processBlock positive twoSlots (validatorsFit gloas)
      (buildersFit gloas) run.processedOk

/-- The last state of a run from genesis has the facts on the payments, from Gloas.

The preset needs a positive payment quorum and at least two slots in an epoch.

From Gloas, each registry of the last state must hold at most 2^40 entries. -/
theorem Run.paymentFacts (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (validatorsFit : .glamsterdam ≤ x.fork → x.state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : ∀ gloas : .glamsterdam ≤ x.fork,
      (x.state.builders gloas).data.size ≤ 2 ^ 40) :
    ForkedPaymentFacts x := by
  induction run with
  -- A genesis state built from deposits is before Gloas.
  | nil => exact fun gloas => absurd (Nat.lt_of_le_of_lt gloas genesis.before) (by decide)
  | snoc pre step ih =>
    have chained := step.chainStep
    -- No step shrinks a registry, so the registries before the last step fit too.
    refine (ih (fun gloas => ?_) fun gloas => ?_).chainStep positive twoSlots chained
      validatorsFit buildersFit
    · exact Nat.le_trans chained.registryGrows
        (validatorsFit (Nat.le_trans gloas chained.fork_le))
    · exact Nat.le_trans (chained.buildersGrowAcross gloas _)
        (buildersFit (Nat.le_trans gloas chained.fork_le))

/-- From Gloas, each queued builder withdrawal of a state of a run from genesis names a builder.

The preset needs a positive payment quorum and at least two slots in an epoch.

Each registry of the state must hold at most 2^40 entries. -/
theorem reachable_builderWithdrawalsInside (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (gloas : .glamsterdam ≤ x.fork) (validatorsFit : x.state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (x.state.builders gloas).data.size ≤ 2 ^ 40) :
    BuilderWithdrawalsInside x.state gloas :=
  (run.paymentFacts positive twoSlots genesis (fun _ => validatorsFit) (fun _ => buildersFit)
    gloas).builderWithdrawalsInside

/-! ## Chains that pay, across the upgrade to Heze -/

/-- A run of steps of a chain from Gloas never shrinks the registry of builders, across forks. -/
theorem buildersGrowAcross_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (early : .glamsterdam ≤ first.fork) (late : .glamsterdam ≤ last.fork) :
    (first.state.builders early).data.size ≤ (last.state.builders late).data.size := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail reach step more =>
    have middle := Nat.le_trans early (fork_le_of_chainSteps reach)
    exact Nat.le_trans (more middle) (step.buildersGrowAcross middle late)

/-- From Gloas, chain steps extend a run of slots and blocks that pay, across forks. -/
private theorem PaymentChain.extend
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The first state, the end of the run and the last state.
    {first start last : ForkedBeaconState preset}
    -- The slots of the payments released and the withdrawals queued so far.
    {released : List Slot} {queued : List BuilderPendingWithdrawal}
    -- A run that pays goes from `first` to `start`.
    (chain : PaymentChain config checks first start released queued)
    -- The fork of `start` is Gloas or later.
    (early : .glamsterdam ≤ start.fork)
    -- The facts on the payments hold at `start`.
    (holds : ForkedPaymentFacts start)
    -- Steps of a chain lead from `start` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) start last)
    -- The registry of `last` holds at most `2^40` validators.
    (validatorsFit : last.state.validators.data.size ≤ 2 ^ 40)
    -- From Gloas, the registry of builders of `last` holds at most `2^40` builders.
    (buildersFit : ∀ late : .glamsterdam ≤ last.fork,
      (last.state.builders late).data.size ≤ 2 ^ 40)
    (within : PqUncrossed start.fork last.fork) :
    -- The run extends to `last`, with more released slots and queued withdrawals.
    ∃ more extra, PaymentChain config checks first last (released ++ more) (queued ++ extra) ∧
      -- The facts on the payments hold at `last`.
      ForkedPaymentFacts last := by
  induction steps with
  | refl => exact ⟨[], [], by simpa only [List.append_nil] using chain, holds⟩
  | @tail middle last reach step more =>
    have gloas : .glamsterdam ≤ middle.fork := Nat.le_trans early (fork_le_of_chainSteps reach)
    obtain ⟨preWithin, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps reach) step.fork_le within
    obtain ⟨added, extra, run, facts⟩ :=
      more (Nat.le_trans step.registryGrows validatorsFit) (fun late =>
        Nat.le_trans (step.buildersGrowAcross late (Nat.le_trans late step.fork_le))
          (buildersFit _)) preWithin
    have after := facts.chainStep positive twoSlots step (fun _ => validatorsFit) buildersFit
    obtain ⟨fork, state⟩ := middle
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      have held := facts gloas
      obtain ⟨paid, release, closes, off, on⟩ := advanceSlot_release positive
        held.covered.parentFresh held.funded held.genesis advancedOk
      -- Off a boundary the slot releases nothing; at a boundary each release reaches the quorum.
      have reaches : ∀ slot ∈ paid, ReachesQuorum config checks state gloas slot := by
        intro slot member
        by_cases atBoundary : advanced.slot % preset.SLOTS_PER_EPOCH = 0
        · exact (on atBoundary slot).mp member
        · rw [off atBoundary] at member
          cases member
      exact ⟨_, _, by
        simpa only [List.append_assoc] using
          run.slot gloas advancedOk release reaches closes upgraded stepWithin, after⟩
    | block engine signed validateResult applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      have held := facts gloas
      obtain ⟨_, _, parentOk, release, paid, closes, sub⟩ := processBlock_paymentRelease positive
        twoSlots held.covered held.bidAt validatorsFit (buildersFit gloas) blockRun.processedOk
      exact ⟨_, _, by
        simpa only [List.append_assoc] using
          run.block gloas engine _ blockRun.processedOk parentOk release sub paid closes, after⟩

/-- From Gloas, a run of chain steps inside one fork keeps the facts on the payments. -/
theorem PaymentFacts.chainSteps {preset : Preset} {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks}
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {first last : BeaconState preset fork}
    -- Steps of a chain lead from the first state to the last one, both of that fork.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, first⟩ ⟨fork, last⟩)
    -- The facts on the payments must hold at the first state.
    (holds : PaymentFacts first gloas)
    -- The registry of validators must hold at most 2^40 entries at the last state.
    (validatorsFit : last.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders must hold at most 2^40 entries at the last state.
    (buildersFit : (last.builders gloas).data.size ≤ 2 ^ 40) : PaymentFacts last gloas := by
  -- Inside one fork no upgrade runs, so the steps do not cross into PQ.
  obtain ⟨_, _, -, facts⟩ := PaymentChain.extend positive twoSlots .refl gloas
    (fun _ => holds) steps validatorsFit (fun _ => buildersFit) (Nat.lt_or_ge _ _)
  exact facts gloas

/-- From Gloas, a run of chain steps is a run of slots and blocks that pay. -/
theorem paymentChain_of_chainSteps
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {first last : ForkedBeaconState preset}
    -- Steps of a chain, which may cross the upgrade to Heze, lead from the first state to the last.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The fork of the first state is Gloas or later.
    (gloas : .glamsterdam ≤ first.fork)
    -- The facts on the payments hold at the first state.
    (holds : PaymentFacts first.state gloas)
    -- The registry of validators must hold at most 2^40 entries at the last state.
    (validatorsFit : last.state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders must hold at most 2^40 entries at the last state.
    (buildersFit : ∀ late : .glamsterdam ≤ last.fork,
      (last.state.builders late).data.size ≤ 2 ^ 40)
    -- The run does not cross into PQ.
    (within : PqUncrossed first.fork last.fork) :
    -- A run of slots and blocks that pay leads from the first state to the last one.
    ∃ released queued, PaymentChain config checks first last released queued := by
  obtain ⟨_, _, chain, -⟩ := PaymentChain.extend positive twoSlots .refl gloas
    (fun _ => holds) steps validatorsFit buildersFit within
  exact ⟨_, _, chain⟩

/-- From Gloas, along a chain through a slot that ends an epoch, that slot pays the quorum once. -/
theorem chainSteps_paysQuorum
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {fork : Base.Fork}
    {first upgraded last : ForkedBeaconState preset} {middle next : BeaconState preset fork}
    -- The fork of the slot is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- Steps of a chain, which may cross the upgrade to Heze, lead to the state before the slot.
    (before : Relation.ReflTransGen (ChainStep config checks) first ⟨fork, middle⟩)
    -- The slot runs on the state of its fork.
    (computed : advanceSlot config checks middle = .ok next)
    -- The upgrades due at the slot it reaches then run, and may reach Heze.
    (upgrades : processUpgrades config checks ⟨fork, next⟩ = .ok upgraded)
    -- Steps of a chain lead from the upgraded state to the last one.
    (behind : Relation.ReflTransGen (ChainStep config checks) upgraded last)
    -- The slot ends an epoch.
    (boundary : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The fork of the first state is Gloas or later.
    (early : .glamsterdam ≤ first.fork)
    -- The facts on the payments hold at the first state.
    (holds : PaymentFacts first.state early)
    -- The registry of validators must hold at most 2^40 entries at the last state.
    (validatorsFit : last.state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders must hold at most 2^40 entries at the last state.
    (buildersFit : ∀ late : .glamsterdam ≤ last.fork,
      (last.state.builders late).data.size ≤ 2 ^ 40)
    -- The chain does not cross into PQ.
    (within : PqUncrossed first.fork last.fork) :
    -- Before the upgrades, the slot appends the withdrawals of some payments `more` to the queue.
    ∃ more : List Slot, (next.builderPendingWithdrawals gloas).data.toList =
        (middle.builderPendingWithdrawals gloas).data.toList ++
          more.map (openWithdrawal middle gloas) ∧
      -- They are exactly the previous epoch's payments reaching the quorum read before payments.
      (∀ slot, slot ∈ more ↔ ReachesQuorum config checks middle gloas slot) ∧
      -- A run of slots and blocks that pay leads from the first state to the last one.
      ∃ released queued, PaymentChain config checks first last released queued ∧
        -- That run releases no payment twice.
        released.Nodup ∧
        -- That run releases each payment of `more`.
        ∀ slot ∈ more, slot ∈ released := by
  have slotStep : ChainStep config checks ⟨fork, middle⟩ upgraded :=
    .slot (bind_ok_iff.mpr ⟨next, computed, upgrades⟩)
  have afterGloas : .glamsterdam ≤ upgraded.fork := Nat.le_trans gloas slotStep.fork_le
  -- Each part of the chain stays on one side of PQ.
  obtain ⟨beforeWithin, restWithin⟩ := within_pq_split (fork_le_of_chainSteps before)
    (fork_le_of_chainSteps (.head slotStep behind)) within
  obtain ⟨slotWithin, behindWithin⟩ :=
    within_pq_split slotStep.fork_le (fork_le_of_chainSteps behind) restWithin
  -- The registries before the slot are at most those at the last state.
  have middleFits := Nat.le_trans (registryGrows_of_chainSteps (.head slotStep behind))
    validatorsFit
  obtain ⟨_, _, chain, facts⟩ := PaymentChain.extend positive twoSlots .refl early
    (fun _ => holds) before middleFits (fun late =>
      Nat.le_trans (buildersGrowAcross_of_chainSteps (.head slotStep behind) late
        (Nat.le_trans afterGloas (fork_le_of_chainSteps behind))) (buildersFit _)) beforeWithin
  have held := facts gloas
  obtain ⟨more, release, closes, -, pays⟩ := advanceSlot_release positive
    held.covered.parentFresh held.funded held.genesis computed
  have exactly := pays boundary
  have upgradedFacts := facts.chainStep positive twoSlots slotStep
    (fun _ => Nat.le_trans (registryGrows_of_chainSteps behind) validatorsFit) fun late =>
      Nat.le_trans (buildersGrowAcross_of_chainSteps behind late
        (Nat.le_trans late (fork_le_of_chainSteps behind))) (buildersFit _)
  obtain ⟨_, _, whole, -⟩ := PaymentChain.extend positive twoSlots
    (chain.slot gloas computed release (fun slot member => (exactly slot).mp member) closes
      upgrades slotWithin) afterGloas upgradedFacts behind validatorsFit buildersFit behindWithin
  exact ⟨more, release.queue, exactly, _, _, whole, whole.nodup,
    fun slot member => List.mem_append_left _ (List.mem_append_right _ member)⟩

end EthLib.Consensus
