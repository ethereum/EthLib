module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseBlock
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseChain
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants

/-!
# Proofs: runs of steps that pay the bid of a block

From Gloas the builder of a block pays its proposer through a pending payment.

A run of slots and blocks from Gloas on releases each payment at most once.

The run may cross the upgrade to Heze.

A payment is paid here when its withdrawal joins the queue of the withdrawals of the builders.

[EIP-7732] adds the builders, their bids and their payments.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## The facts on the payments -/

/-- From Gloas, the facts on the payments that the steps of a chain assume. -/
structure PaymentFacts (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Prop where
  -- The builder debt invariant holds, so the balance of each builder covers its debt.
  covered : BuilderDebtCovered state gloas
  -- A payment with weight has an amount.
  funded : WeightedPaymentsFunded state gloas
  -- In the genesis epoch, the first half of the window is empty.
  genesis : GenesisFirstHalfEmpty state gloas
  -- A latest bid with a value is at the slot of the latest block.
  bidAt : ValuedBidAtLatestBlock state gloas
  -- Each queued builder withdrawal has a positive amount.
  queued : QueuedWithdrawalsFunded state gloas

/-- The upgrade to Gloas starts with the facts on the payments. -/
theorem paymentFacts_upgradeToGloas {pre : BeaconState preset .fusaka}
    {post : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok post) :
    PaymentFacts post (by decide) :=
  ⟨builderDebtCovered_upgradeToGloas computed, weightedPaymentsFunded_upgradeToGloas computed,
    genesisFirstHalfEmpty_upgradeToGloas computed, valuedBidAtLatestBlock_upgradeToGloas computed,
    -- The upgrade starts with an empty queue of builder withdrawals.
    fun pending member => by
      rw [(upgradeToGloas_builderFields computed).2.1] at member
      simp at member⟩

/-- The upgrade to Heze keeps the facts on the payments. -/
theorem PaymentFacts.upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (holds : PaymentFacts pre (by decide))
    (computed : upgradeToHeze config pre = .ok post) : PaymentFacts post (by decide) :=
  ⟨BuilderDebtCovered.upgradeToHeze holds.covered computed,
    WeightedPaymentsFunded.upgradeToHeze holds.funded computed,
    GenesisFirstHalfEmpty.upgradeToHeze holds.genesis computed,
    ValuedBidAtLatestBlock.upgradeToHeze holds.bidAt computed, by
      -- The upgrade carries the queue of builder withdrawals.
      obtain rfl := upgradeToHeze_ok_iff.mp computed
      exact holds.queued⟩

/-- From Gloas, with a positive quorum, one slot keeps the facts on the payments. -/
theorem PaymentFacts.advanceSlot (positive : preset.PaymentQuorumPositive)
    {gloas : .glamsterdam ≤ fork} (holds : PaymentFacts state gloas)
    (computed : advanceSlot config checks state = .ok after) : PaymentFacts after gloas :=
  ⟨BuilderDebtCovered.advanceSlot positive holds.covered computed,
    WeightedPaymentsFunded.advanceSlot holds.funded computed,
    GenesisFirstHalfEmpty.advanceSlot holds.genesis computed,
    ValuedBidAtLatestBlock.advanceSlot holds.bidAt computed, by
      -- A slot queues only the withdrawals of open payments.
      obtain ⟨_, release, closes, -⟩ := advanceSlot_release positive holds.covered.parentFresh
        holds.funded holds.genesis computed
      exact (PaymentStep.of_release release closes).queuedFunded holds.queued⟩

/-- From Gloas, a block keeps the facts on the payments.

The preset needs a positive payment quorum and at least two slots in an epoch.

Each registry must hold at most 2^40 entries after the block. -/
theorem PaymentFacts.processBlock (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} (holds : PaymentFacts state gloas)
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    PaymentFacts after gloas :=
  ⟨BuilderDebtCovered.processBlock positive twoSlots holds.covered validatorsFit buildersFit
      computed,
    WeightedPaymentsFunded.processBlock holds.funded computed,
    GenesisFirstHalfEmpty.processBlock holds.genesis computed,
    ValuedBidAtLatestBlock.processBlock gloas computed, by
      -- A block queues only the withdrawal of an open payment, and drops a prefix of the queue.
      obtain ⟨_, step, -⟩ := processBlock_paymentStep positive twoSlots holds.covered holds.bidAt
        validatorsFit buildersFit computed
      exact step.queuedFunded holds.queued⟩

/-- With the facts on the payments, each queued builder withdrawal names a builder of the registry.
-/
theorem PaymentFacts.builderWithdrawalsInside {gloas : .glamsterdam ≤ fork}
    (holds : PaymentFacts state gloas) : BuilderWithdrawalsInside state gloas :=
  holds.covered.builderWithdrawalsInside holds.queued

/-! ## Runs of steps -/

/-- Steps that queue the withdrawals of open payments, one after another, from a first state.

A run carries the slots of the payments it releases, and the withdrawals it queues for them.

Those lists are the lists of its steps, in order.

Each step queues the withdrawal of each payment it releases, as read on the state before it. -/
inductive PaymentRun (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    BeaconState preset fork → List Slot → List BuilderPendingWithdrawal → Prop
  /-- A state is a run of no step to itself. -/
  | refl : PaymentRun state gloas state [] []
  /-- A run followed by one more step. -/
  | step {second third : BeaconState preset fork} {released more : List Slot}
    {queued : List BuilderPendingWithdrawal} :
    PaymentRun state gloas second released queued → PaymentStep second third gloas more →
    PaymentRun state gloas third (released ++ more)
      (queued ++ more.map (openWithdrawal second gloas))

/-- Two runs, one after the other, are a run. -/
theorem PaymentRun.append {gloas : .glamsterdam ≤ fork}
    {first second third : BeaconState preset fork} {released more : List Slot}
    {queued extra : List BuilderPendingWithdrawal}
    (one : PaymentRun first gloas second released queued)
    (two : PaymentRun second gloas third more extra) :
    PaymentRun first gloas third (released ++ more) (queued ++ extra) := by
  induction two with
  | refl => simpa using one
  | step _ step ih => simpa [← List.append_assoc] using .step ih step

/-- Dropping a prefix, appending, then dropping again is one drop from the appended list. -/
private theorem drop_append_drop {α : Type*} (items extra : List α) (first second : Nat) :
    (items.drop first ++ extra).drop second =
      (items ++ extra).drop (min first items.length + second) := by
  by_cases fits : first ≤ items.length
  · rw [Nat.min_eq_left fits, ← List.drop_drop, List.drop_append_of_le_length fits]
  · rw [Nat.min_eq_right (by omega), List.drop_of_length_le (show items.length ≤ first by omega),
      List.nil_append, List.drop_append]
    simp

/-- A run queues its withdrawals after the queue of its first state, and drops a prefix. -/
theorem PaymentRun.queue {gloas : .glamsterdam ≤ fork} {released : List Slot}
    {queued : List BuilderPendingWithdrawal} (run : PaymentRun state gloas after released queued) :
    ∃ count, (after.builderPendingWithdrawals gloas).data.toList =
      ((state.builderPendingWithdrawals gloas).data.toList ++ queued).drop count := by
  induction run with
  | refl => exact ⟨0, by simp⟩
  | step _ step ih =>
    obtain ⟨before, before_queue⟩ := ih
    obtain ⟨more, more_queue⟩ := step.queue
    exact ⟨min before _ + more, by
      rw [more_queue, before_queue, drop_append_drop, List.append_assoc]⟩

/-- A step after payments that are closed and older than its first state keeps them so.

It adds its own, and releases no payment twice. -/
private theorem PaymentStep.nodup_closed {gloas : .glamsterdam ≤ fork} {released more : List Slot}
    (step : PaymentStep state after gloas more) (nodup : released.Nodup)
    (closed : ∀ slot ∈ released, ¬ PaymentOpen state gloas slot ∧ slot < state.slot) :
    (released ++ more).Nodup ∧
      ∀ slot ∈ released ++ more, ¬ PaymentOpen after gloas slot ∧ slot < after.slot := by
  refine ⟨List.nodup_append.mpr ⟨nodup, step.nodup, fun slot old slot' new same => ?_⟩,
    fun slot member => ?_⟩
  · subst same
    -- The step reopens only a payment at its own slot or later, so it cannot release it again.
    exact (closed slot old).1 (step.opened slot new)
  · rcases List.mem_append.mp member with old | new
    · obtain ⟨shut, older⟩ := closed slot old
      exact ⟨step.keepsClosed shut older, UInt64.lt_of_lt_of_le older step.forward⟩
    · exact ⟨step.closes slot new, UInt64.lt_of_lt_of_le (step.past slot new) step.forward⟩

/-- A run releases no payment twice, and leaves each one closed and older than its last slot. -/
private theorem PaymentRun.nodup_closed {gloas : .glamsterdam ≤ fork} {released : List Slot}
    {queued : List BuilderPendingWithdrawal} (run : PaymentRun state gloas after released queued) :
    released.Nodup ∧ ∀ slot ∈ released, ¬ PaymentOpen after gloas slot ∧ slot < after.slot := by
  induction run with
  | refl => simp
  | step _ step ih => exact step.nodup_closed ih.1 ih.2

/-- Each payment that a run releases is closed after it. -/
theorem PaymentRun.closed {gloas : .glamsterdam ≤ fork} {released : List Slot}
    {queued : List BuilderPendingWithdrawal} (run : PaymentRun state gloas after released queued) :
    ∀ slot ∈ released, ¬ PaymentOpen after gloas slot := by
  exact fun slot mem => (run.nodup_closed.2 slot mem).1

/-- Each payment that a run releases is older than the slot of its last state. -/
theorem PaymentRun.past {gloas : .glamsterdam ≤ fork} {released : List Slot}
    {queued : List BuilderPendingWithdrawal} (run : PaymentRun state gloas after released queued) :
    ∀ slot ∈ released, slot < after.slot := by
  exact fun slot mem => (run.nodup_closed.2 slot mem).2

/-- A run releases each payment at most once. -/
theorem PaymentRun.nodup {gloas : .glamsterdam ≤ fork} {released : List Slot}
    {queued : List BuilderPendingWithdrawal} (run : PaymentRun state gloas after released queued) :
    released.Nodup :=
  run.nodup_closed.1

/-! ## Upgrades keep the payments -/

/-- From Gloas on and before PQ, the upgrade to the next fork is the upgrade from Gloas to Heze. -/
theorem upgradeNext_eq_upgradeToHeze {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : .glamsterdam ≤ pre.fork)
    (beforePq : post.val.fork < .pq) :
    ∃ state : BeaconState preset .glamsterdam, pre = ⟨.glamsterdam, state⟩ ∧
      post.val = ⟨.hegota, upgradeHezeFields config state⟩ := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- Heze follows Gloas.
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨state, rfl, rfl⟩
  -- PQ follows Heze, which the bound rules out.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd beforePq (Nat.lt_irrefl _)
  all_goals first
    | (dsimp only at early; exact absurd early (by decide))
    | (simp only [upgradeNext] at computed; cases computed)

/-- From Gloas on, a payment open after the upgrades due at a slot was open before them.

The upgrade to Heze copies the slot, the pending payments and the latest block header.

Of the latest bid, it keeps the slot and the value.

The upgrades must not cross into PQ, whose upgrade recomputes the pending payments. -/
theorem paymentOpen_of_processUpgrades {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    (early : .glamsterdam ≤ forked.fork) (late : .glamsterdam ≤ after.fork)
    (within : PqUncrossed forked.fork after.fork) {slot : Slot}
    (held : PaymentOpen after.state late slot) : PaymentOpen forked.state early slot := by
  refine (processUpgrades_induction_within (property := fun upgraded : ForkedBeaconState preset =>
    .glamsterdam ≤ upgraded.fork ∧ ∀ (late : .glamsterdam ≤ upgraded.fork) (slot : Slot),
      PaymentOpen upgraded.state late slot → PaymentOpen forked.state early slot)
    (fun {pre post} ⟨since, back⟩ stepOk beforePq => ?_) ⟨early, fun _ _ held => held⟩ computed
    within).2 late slot held
  -- The upgrade to Heze copies every field that a payment reads.
  obtain ⟨state, rfl, same⟩ := upgradeNext_eq_upgradeToHeze stepOk since beforePq
  obtain ⟨post, _⟩ := post
  dsimp only at same
  subst same
  exact ⟨show Base.Fork.glamsterdam ≤ .hegota by decide, fun _ slot held => back since slot held⟩

/-! ## Chains -/

/-- Two releases between the same two states queue the same withdrawals.

So the withdrawals that a release queues are fixed by its two states. -/
theorem PaymentRelease.map_eq {gloas : .glamsterdam ≤ fork} {released other : List Slot}
    (one : PaymentRelease state after gloas released)
    (two : PaymentRelease state after gloas other) :
    released.map (openWithdrawal state gloas) = other.map (openWithdrawal state gloas) :=
  List.append_cancel_left (one.queue.symm.trans two.queue)

/-- Slots and blocks one after another from a first state, each from Gloas on, across forks.

The upgrades after a slot do not cross into PQ, whose upgrade recomputes the pending payments.

A run carries the slots of the payments it releases, and the withdrawals it queues for them.

The withdrawals that each step queues are fixed by the states that the step computes.

Its payments are fixed too, up to their order. -/
inductive PaymentChain (config : Config) (checks : SignatureChecks)
    (first : ForkedBeaconState preset) :
    ForkedBeaconState preset → List Slot → List BuilderPendingWithdrawal → Prop
  /-- A state is a run of no step to itself. -/
  | refl : PaymentChain config checks first first [] []
  /-- A run followed by one slot, then the upgrades due at the slot it reaches. -/
  | slot {fork : Base.Fork} {second advanced : BeaconState preset fork}
    {third : ForkedBeaconState preset} {released more : List Slot}
    {queued : List BuilderPendingWithdrawal} (gloas : .glamsterdam ≤ fork) :
    PaymentChain config checks first ⟨fork, second⟩ released queued →
    -- A slot releases the payments of a release from the state before it to the state after it.
    advanceSlot config checks second = .ok advanced → PaymentRelease second advanced gloas more →
    -- Each of them reaches the quorum that the epoch transition computes after that slot.
    --
    -- So a slot lists only payments that reach the quorum.
    (∀ slot ∈ more, ReachesQuorum config checks second gloas slot) →
    -- A slot releases on the state it reaches, before the upgrades due at that slot.
    --
    -- So the last slot of Gloas releases on a Gloas state, and the upgrade to Heze then follows.
    --
    -- Each released payment is closed after the slot, before the upgrades.
    (∀ slot ∈ more, ¬ PaymentOpen advanced gloas slot) →
    processUpgrades config checks ⟨fork, advanced⟩ = .ok third →
    PqUncrossed fork third.fork →
    PaymentChain config checks first third (released ++ more)
      (queued ++ more.map (openWithdrawal second gloas))
  /-- A run followed by one block. -/
  | block {fork : Base.Fork} {second parented third : BeaconState preset fork}
    {released more : List Slot} {queued : List BuilderPendingWithdrawal}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) :
    PaymentChain config checks first ⟨fork, second⟩ released queued →
    Consensus.processBlock config checks engine second block = .ok third →
    Consensus.processParentExecutionPayload config checks second gloas block.body = .ok parented →
    -- A block releases those of a release up to the state that the payload of its parent computes.
    PaymentRelease second parented gloas more →
    -- It releases at most the payment of its parent, so a block lists only that payment.
    --
    -- The rest of the block releases nothing, and may pay out a prefix of the queue.
    more.Sublist [second.latestBlockHeader.slot] → PaymentStep parented third gloas [] →
    -- Each released payment is closed after its step.
    (∀ slot ∈ more, ¬ PaymentOpen third gloas slot) →
    PaymentChain config checks first ⟨fork, third⟩ (released ++ more)
      (queued ++ more.map (openWithdrawal second gloas))

/-- A run of slots and blocks releases no payment twice, and leaves each released one closed.

Each released payment is also older than the slot of the last state. -/
private theorem PaymentChain.nodup_closed {first last : ForkedBeaconState preset}
    {released : List Slot} {queued : List BuilderPendingWithdrawal}
    (chain : PaymentChain config checks first last released queued) :
    released.Nodup ∧ ∀ slot ∈ released,
      (∀ late : .glamsterdam ≤ last.fork, ¬ PaymentOpen last.state late slot) ∧
        slot < last.state.slot := by
  induction chain with
  | refl => simp
  | slot gloas _ _ release _ closes upgraded within ih =>
    obtain ⟨nodup, closed⟩ := (PaymentStep.of_release release closes).nodup_closed ih.1
      fun slot old => ⟨(ih.2 slot old).1 gloas, (ih.2 slot old).2⟩
    refine ⟨nodup, fun slot member => ?_⟩
    obtain ⟨shut, older⟩ := closed slot member
    -- A payment closed after the slot stays closed through the upgrades, at the same slot.
    refine ⟨fun late held =>
      shut (paymentOpen_of_processUpgrades upgraded gloas late within held), ?_⟩
    rw [processUpgrades_slot upgraded]
    exact older
  | block gloas _ _ _ _ _ release _ paid closes ih =>
    obtain ⟨nodup, closed⟩ := (PaymentStep.of_release_trans release paid closes).nodup_closed ih.1
      fun slot old => ⟨(ih.2 slot old).1 gloas, (ih.2 slot old).2⟩
    exact ⟨nodup, fun slot member => ⟨fun _ => (closed slot member).1, (closed slot member).2⟩⟩

/-- A run of slots and blocks releases each payment at most once, across the upgrade to Heze. -/
theorem PaymentChain.nodup {first last : ForkedBeaconState preset} {released : List Slot}
    {queued : List BuilderPendingWithdrawal}
    (chain : PaymentChain config checks first last released queued) : released.Nodup :=
  chain.nodup_closed.1

/-- A run of slots and blocks never moves the fork back. -/
private theorem PaymentChain.fork_le {first last : ForkedBeaconState preset}
    {released : List Slot} {queued : List BuilderPendingWithdrawal}
    (chain : PaymentChain config checks first last released queued) :
    first.fork ≤ last.fork := by
  induction chain with
  | refl => exact Nat.le_refl _
  | slot _ _ _ _ _ _ upgraded _ ih => exact Nat.le_trans ih (processUpgrades_fork_le upgraded :)
  | block _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- A run of slots and blocks inside one fork is a run of payment steps, with the same lists.

Inside one fork, the upgrades after each slot leave the state as it is. -/
theorem PaymentChain.paymentRun {fork : Base.Fork} (gloas : .glamsterdam ≤ fork)
    {state after : BeaconState preset fork} {released : List Slot}
    {queued : List BuilderPendingWithdrawal}
    (chain : PaymentChain config checks ⟨fork, state⟩ ⟨fork, after⟩ released queued) :
    PaymentRun state gloas after released queued := by
  have holds : ∀ {last : ForkedBeaconState preset} {released : List Slot}
      {queued : List BuilderPendingWithdrawal},
      PaymentChain config checks ⟨fork, state⟩ last released queued →
      ∀ {after : BeaconState preset fork}, last = ⟨fork, after⟩ →
        PaymentRun state gloas after released queued := by
    intro last released queued chain
    induction chain with
    | refl =>
      intro after same
      cases same
      exact .refl
    | @slot middle second advanced third _ _ _ _ reach _ release _ closes upgraded _ ih =>
      intro after same
      subst same
      -- The fork of the chain stays the same, so the upgrades after the slot change nothing.
      have early := reach.fork_le
      have late := processUpgrades_fork_le upgraded
      obtain rfl : middle = fork := Fork.ctorIdx_injective (Nat.le_antisymm late early)
      cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
      exact .step (ih rfl) (.of_release release closes)
    | block _ _ _ _ _ _ release _ paid closes ih =>
      intro after same
      cases same
      exact .step (ih rfl) (.of_release_trans release paid closes)
  exact holds chain rfl

end EthLib.Consensus
