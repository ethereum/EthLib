module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseBlock
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseChain
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
public import EthLib.Consensus.Proofs.PaymentWeight

import EthLib.Consensus.Proofs.Transition.EffectiveKept

/-!
# Proofs: runs of steps that pay the bid of a block

From Gloas the builder of a block pays its proposer through a pending payment.

A run of slots and blocks from Gloas on releases each payment at most once.

A payment is paid here when its withdrawal joins the queue of the withdrawals of the builders.

[EIP-7732] adds the builders, their bids and their payments.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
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

/-- From Gloas on, a payment open after the upgrades due at a slot was open before them.

No upgrade follows Gloas, so the upgrades that succeed leave the state as it is. -/
theorem paymentOpen_of_processUpgrades {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    (early : .glamsterdam ≤ forked.fork) (late : .glamsterdam ≤ after.fork) {slot : Slot}
    (held : PaymentOpen after.state late slot) : PaymentOpen forked.state early slot := by
  refine (processUpgrades_induction (property := fun upgraded : ForkedBeaconState preset =>
    .glamsterdam ≤ upgraded.fork ∧ ∀ (late : .glamsterdam ≤ upgraded.fork) (slot : Slot),
      PaymentOpen upgraded.state late slot → PaymentOpen forked.state early slot)
    (fun {pre post} ⟨since, _⟩ stepOk => ?_) ⟨early, fun _ _ held => held⟩ computed).2
    late slot held
  -- No upgrade follows Gloas.
  exact absurd stepOk (upgradeNext_ne_ok_of_glamsterdam_le since)

/-! ## Chains -/

/-- Slots and blocks one after another from a first state, each from Gloas on, across forks.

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
    -- Each released payment is closed after the slot, before the upgrades.
    (∀ slot ∈ more, ¬ PaymentOpen advanced gloas slot) →
    processUpgrades config checks ⟨fork, advanced⟩ = .ok third →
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
  | slot gloas _ _ release _ closes upgraded ih =>
    obtain ⟨nodup, closed⟩ := (PaymentStep.of_release release closes).nodup_closed ih.1
      fun slot old => ⟨(ih.2 slot old).1 gloas, (ih.2 slot old).2⟩
    refine ⟨nodup, fun slot member => ?_⟩
    obtain ⟨shut, older⟩ := closed slot member
    -- A payment closed after the slot stays closed through the upgrades, at the same slot.
    refine ⟨fun late held => shut (paymentOpen_of_processUpgrades upgraded gloas late held), ?_⟩
    rw [processUpgrades_slot upgraded]
    exact older
  | block gloas _ _ _ _ _ release _ paid closes ih =>
    obtain ⟨nodup, closed⟩ := (PaymentStep.of_release_trans release paid closes).nodup_closed ih.1
      fun slot old => ⟨(ih.2 slot old).1 gloas, (ih.2 slot old).2⟩
    exact ⟨nodup, fun slot member => ⟨fun _ => (closed slot member).1, (closed slot member).2⟩⟩

/-- A run of slots and blocks releases each payment at most once. -/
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
  | slot _ _ _ _ _ _ upgraded ih => exact Nat.le_trans ih (processUpgrades_fork_le upgraded :)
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
    | @slot middle second advanced third _ _ _ _ reach _ release _ closes upgraded ih =>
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


/-! ## Exact epoch-boundary payment release -/

-- A successful boundary transition computes a threshold that equals the pre-slot threshold.
private theorem boundary_quorum (gloas : .glamsterdam ≤ fork)
    (computed : advanceSlot config checks state = .ok after)
    (boundary : after.slot % preset.SLOTS_PER_EPOCH = 0) :
    ∃ cached pending quorum, processSlot state = .ok cached ∧
      epochBeforePayments config checks cached = .ok pending ∧
      getBuilderPaymentQuorumThreshold pending = .ok quorum ∧
      getBuilderPaymentQuorumThreshold state = .ok quorum := by
  obtain ⟨_, cached, -, cache, -, inside | settled⟩ :=
    advanceSlot_builderSplit (gloas := gloas) computed
  · obtain ⟨nonzero, rfl⟩ := inside
    exact absurd boundary nonzero
  obtain ⟨-, pending, paid, prefixOk, -, paidOk, -⟩ := settled
  obtain ⟨quorum, read, -⟩ := processBuilderPendingPayments_spec paidOk
  have same :=
    getBuilderPaymentQuorumThreshold_processSlot_epochBeforePayments cache prefixOk
  exact ⟨cached, pending, quorum, cache, prefixOk, read, same.symm.trans read⟩

-- A slot of the previous epoch sits in the first half of the payment window.
private theorem previousEpoch_position (positive : preset.PaymentQuorumPositive) {slot : Slot}
    (previous : (getCurrentEpoch state).toNat = (computeEpochAtSlot preset slot).toNat + 1) :
    slotPaymentPosition state slot = some (slot % preset.SLOTS_PER_EPOCH) ∧
      (slot % preset.SLOTS_PER_EPOCH).toNat < preset.SLOTS_PER_EPOCH.toNat := by
  have different : computeEpochAtSlot preset slot ≠ getCurrentEpoch state := by
    intro same
    rw [same] at previous
    omega
  have prior : computeEpochAtSlot preset slot = getPreviousEpoch state := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat, previous, Nat.add_sub_cancel]
  constructor
  · unfold slotPaymentPosition
    rw [ite_eq_right different, ite_eq_left prior]
  · rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ positive.slotsPerEpoch_bounds.1

-- The existential witnesses of `ReachesQuorum` are fixed by the successful computations.
private theorem reachesQuorum_iff_weight_ge (gloas : .glamsterdam ≤ fork)
    {cached pending : BeaconState preset fork} {quorum position : UInt64} {slot : Slot}
    -- The slot step caches the state root.
    (cache : processSlot state = .ok cached)
    -- The epoch stages before payments succeed.
    (prefixOk : epochBeforePayments config checks cached = .ok pending)
    -- The quorum threshold is read on the pending state.
    (read : getBuilderPaymentQuorumThreshold pending = .ok quorum)
    -- The slot sits at `position` in the first half of the payment window.
    (located : slotPaymentPosition state slot = some position)
    -- The position is in the first half of the window.
    (first : position.toNat < preset.SLOTS_PER_EPOCH.toNat) :
    -- Quorum is reached exactly when the slot weight meets the threshold.
    ReachesQuorum config checks state gloas slot ↔
      quorum.toNat ≤ (⟨fork, state⟩ : ForkedBeaconState preset).slotPaymentWeight slot := by
  have weight : (⟨fork, state⟩ : ForkedBeaconState preset).slotPaymentWeight slot =
      (paymentAt state gloas position.toNat).weight.toNat := by
    simp only [ForkedBeaconState.slotPaymentWeight, gloas, ↓reduceDIte, located]
  rw [weight, ← UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨_, _, _, _, cache', prefixOk', read', located', -, enough⟩
    cases cache'.symm.trans cache
    cases prefixOk'.symm.trans prefixOk
    cases read'.symm.trans read
    cases located'.symm.trans located
    exact enough
  · exact fun enough => ⟨cached, pending, quorum, position, cache, prefixOk, read, located,
      first, enough⟩

/-- At an epoch boundary, a previous-epoch slot releases its payment iff its weight meets quorum.

Equality with the pre-slot threshold already queues the withdrawal and closes the payment. -/
theorem advanceSlot_paymentRelease_iff (gloas : .glamsterdam ≤ fork)
    -- The preset has positive quorum parameters.
    (positive : preset.PaymentQuorumPositive)
    -- The payment invariants hold before the slot.
    (facts : PaymentFacts state gloas)
    -- The slot transition succeeds.
    (computed : advanceSlot config checks state = .ok after)
    -- The transition lands on an epoch boundary.
    (boundary : after.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The slot belongs to the epoch before the current epoch of `state`.
    {slot : Slot}
    -- The current epoch is one ahead of the slot's epoch.
    (previous : (getCurrentEpoch state).toNat = (computeEpochAtSlot preset slot).toNat + 1) :
    -- Shorthand for the pre-slot payment weight of the slot.
    let w := (⟨fork, state⟩ : ForkedBeaconState preset).slotPaymentWeight slot
    -- There exist the quorum threshold and the list of slots released at this boundary.
    ∃ quorum released,
      -- The quorum threshold is read directly on `state`.
      getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      -- The step releases the slots in `released`.
      PaymentRelease state after gloas released ∧
      -- Quorum is reached exactly when the slot weight meets the threshold.
      (ReachesQuorum config checks state gloas slot ↔ quorum.toNat ≤ w) ∧
      -- The slot is released exactly when its weight meets the threshold.
      (slot ∈ released ↔ quorum.toNat ≤ w) ∧
      -- At equality, the slot is released, its withdrawal is queued, and the payment closes.
      (w = quorum.toNat →
        slot ∈ released ∧
        openWithdrawal state gloas slot ∈ (after.builderPendingWithdrawals gloas).data.toList ∧
        ¬ PaymentOpen after gloas slot) := by
  obtain ⟨cached, pending, quorum, cache, prefixOk, read, original⟩ :=
    boundary_quorum gloas computed boundary
  obtain ⟨located, first⟩ := previousEpoch_position positive previous
  have test := reachesQuorum_iff_weight_ge gloas cache prefixOk read located first
  obtain ⟨released, release, closed, -, atBoundary⟩ :=
    advanceSlot_release positive facts.covered.parentFresh facts.funded facts.genesis computed
  have iffReleased := (atBoundary boundary slot).trans test
  refine ⟨quorum, released, original, release, test, iffReleased, ?_⟩
  intro equality
  have member := iffReleased.mpr (Nat.le_of_eq equality.symm)
  refine ⟨member, ?_, closed slot member⟩
  rw [release.queue]
  exact List.mem_append_right _ (List.mem_map_of_mem member)

/-- An epoch-boundary shift removes a previous-epoch slot from the payment window with zero weight.

This does not assert closure of the separate late parent payment path. -/
theorem advanceSlot_paymentWindow_exit (gloas : .glamsterdam ≤ fork)
    -- The slot transition succeeds.
    (computed : advanceSlot config checks state = .ok after)
    -- The transition lands on an epoch boundary.
    (boundary : after.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The slot belongs to the epoch before the current epoch of `state`.
    {slot : Slot}
    -- The current epoch is one ahead of the slot's epoch.
    (previous : (getCurrentEpoch state).toNat = (computeEpochAtSlot preset slot).toNat + 1) :
    -- After the shift, the slot has no position in the window, is not in it, and has weight 0.
    slotPaymentPosition after slot = none ∧
      ¬ PaymentInWindow after gloas slot ∧
      (⟨fork, after⟩ : ForkedBeaconState preset).slotPaymentWeight slot = 0 := by
  have advanced : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary (advanceSlot_slot computed) boundary
  have old : computeEpochAtSlot preset slot ≠ getCurrentEpoch after := by
    intro eq
    rw [eq] at previous
    omega
  have older : computeEpochAtSlot preset slot ≠ getPreviousEpoch after := by
    intro eq
    rw [eq, getPreviousEpoch_toNat] at previous
    omega
  have gone : slotPaymentPosition after slot = none := by
    simp only [slotPaymentPosition, old, older, ↓reduceIte]
  refine ⟨gone, ?_, ?_⟩
  · rintro ⟨position, found, -⟩
    rw [gone] at found
    cases found
  · simp only [ForkedBeaconState.slotPaymentWeight, gloas, ↓reduceDIte, gone]

end EthLib.Consensus
