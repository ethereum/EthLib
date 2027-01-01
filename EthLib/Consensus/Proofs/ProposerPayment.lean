module

public import EthLib.Consensus.Proofs.PaymentWeight
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseRun
public import EthLib.Consensus.Proofs.Transition.SlashedNames
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# Proofs: the payment of a proposer whose block gets the quorum of same-slot votes

From Gloas, the builder of a block owes the proposer the value of its bid.

A child block that settles the payload queues the payment, or the epoch transition does on a quorum.

[EIP-7732] states this property as proposer unconditional payment.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- At the end of an epoch, a slot of the previous epoch reaches the quorum iff its weight does. -/
private theorem advanceSlot_reachesQuorum_iff {fork : Fork} {state after : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The slot step takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after)
    -- That step ends an epoch.
    (ends : after.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch that it ends is the one after the epoch of the slot.
    {slot : Slot} (following : (computeEpochAtSlot preset slot).toNat + 1 =
      (getCurrentEpoch state).toNat) :
    -- The state before the step reads a quorum.
    ∃ quorum, getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      -- The slot reaches the quorum of the payments step iff its weight reaches that quorum.
      (ReachesQuorum config checks state gloas slot ↔
        quorum.toNat ≤ (⟨fork, state⟩ : ForkedBeaconState preset).slotPaymentWeight slot) := by
  -- The slot step reads the quorum on the states before the payments step.
  obtain ⟨_, cached, -, cachedOk, -, ⟨inside, rfl⟩ | ⟨-, pending, _, pendingOk, -, paidOk, -⟩⟩ :=
    advanceSlot_builderSplit (gloas := gloas) computed
  · exact absurd ends inside
  obtain ⟨quorum, quorumOk, -⟩ := processBuilderPendingPayments_spec paidOk
  -- Neither the slot step nor a stage before the payments changes the quorum, so `state` reads it.
  have same := getBuilderPaymentQuorumThreshold_processSlot_epochBeforePayments cachedOk pendingOk
  -- The slot is of the previous epoch, so its payment is in the first half of the window.
  have previous : computeEpochAtSlot preset slot = getPreviousEpoch state := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat]
    omega
  have distinct : getPreviousEpoch state ≠ getCurrentEpoch state := fun same => by
    have := congrArg UInt64.toNat same
    rw [getPreviousEpoch_toNat] at this
    omega
  have located : slotPaymentPosition state slot = some (slot % preset.SLOTS_PER_EPOCH) := by
    unfold slotPaymentPosition
    simp [previous, distinct]
  have below : (slot % preset.SLOTS_PER_EPOCH).toNat < preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ preset.slotsPerEpoch_toNat_pos
  have weight : (⟨fork, state⟩ : ForkedBeaconState preset).slotPaymentWeight slot =
      (paymentAt state gloas (slot % preset.SLOTS_PER_EPOCH).toNat).weight.toNat := by
    simp only [ForkedBeaconState.slotPaymentWeight, gloas, ↓reduceDIte, located]
  refine ⟨quorum, same.symm.trans quorumOk, ?_⟩
  rw [weight, ← UInt64.le_iff_toNat_le]
  -- The successful steps fix the states and the quorum that the release test reads.
  constructor
  · rintro ⟨_, _, _, _, cached', pending', quorum', located', -, enough⟩
    cases cached'.symm.trans cachedOk
    cases pending'.symm.trans pendingOk
    cases quorum'.symm.trans quorumOk
    cases located'.symm.trans located
    exact enough
  · exact fun enough => ⟨cached, pending, quorum, _, cachedOk, pendingOk, quorumOk, located, below,
      enough⟩

/-- At the end of an epoch, a slot of the previous epoch releases its payment iff it has the quorum.

The quorum is the one that the state before the slot step reads. -/
theorem advanceSlot_paymentRelease_iff {fork : Fork} {state after : BeaconState preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- The parent payment is fresh, as the builder debt invariant gives.
    (fresh : ParentPaymentFresh state gloas)
    -- A payment with a positive weight has a positive amount, as on a chain from Gloas.
    (paid : WeightedPaymentsFunded state gloas)
    -- The window's first half is empty in the genesis epoch, as on a chain from Gloas.
    (genesis : GenesisFirstHalfEmpty state gloas)
    -- The slot step takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after)
    -- That step ends an epoch.
    (ends : after.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch that it ends is the one after the epoch of the slot.
    {slot : Slot} (following : (computeEpochAtSlot preset slot).toNat + 1 =
      (getCurrentEpoch state).toNat) :
    -- The state before the step reads a quorum, and the step releases the payments of a list.
    ∃ quorum released, getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      PaymentRelease state after gloas released ∧
      -- The list holds the slot iff the weight of its payment before the step reaches the quorum.
      (slot ∈ released ↔
        quorum.toNat ≤ (⟨fork, state⟩ : ForkedBeaconState preset).slotPaymentWeight slot) := by
  obtain ⟨released, release, -, -, pays⟩ := advanceSlot_release positive fresh paid genesis computed
  obtain ⟨quorum, quorumOk, reaches⟩ :=
    advanceSlot_reachesQuorum_iff (gloas := gloas) computed ends following
  exact ⟨quorum, released, quorumOk, release, (pays ends slot).trans reaches⟩

/-- From Gloas, a payment that its new same-slot voters bring to the quorum is released.

The release comes at the end of the epoch after the slot, and queues a withdrawal to the proposer.

A slashing of the proposer cancels the payment, so the amount premise excludes it.

The run starts after the slot, and the payment keeps a positive amount until that end. -/
theorem Run.slotPaymentReleased_of_quorum
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {x : ForkedBeaconState preset} {fork : Fork} {middle next : BeaconState preset fork}
    -- A run goes from `x` to `middle`, and `slot` is the slot of the payment.
    (run : Run config checks x ⟨fork, middle⟩) (slot : Slot)
    -- The fork of `x` is Gloas or later.
    (gloasStart : .glamsterdam ≤ x.fork)
    -- The fork of `middle` is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The run starts after the slot, so no block of the run writes the bid of the slot.
    (started : slot < x.state.slot)
    -- The payment still has an amount at `middle`: no payload paid it and no slashing cancelled it.
    (funded : 0 < (⟨fork, middle⟩ : ForkedBeaconState preset).slotPaymentAmount slot)
    -- Take some voters, and a balance for each of them.
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat)
    -- At `x`, each voter is in the registry with no flag in the epoch of the slot.
    (unflagged : ∀ i ∈ voters, x.slotEpochFlags slot i = some 0)
    -- At `middle`, each voter has a flag in the epoch of the slot.
    (flagged : ∀ i ∈ voters, ∃ flags,
      (⟨fork, middle⟩ : ForkedBeaconState preset).slotEpochFlags slot i = some flags ∧ flags ≠ 0)
    -- Each vote of a voter in a block of the run, for a slot of that epoch, is for that slot.
    (sameSlot : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ data, (i, data) ∈ step.votes →
        computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It is at the slot, and for the block of the slot, read before the block.
        data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true)
    -- Before each step of the run, each voter's effective balance is at least its given bound.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- The facts on the payments hold at `middle`, as on every chain from Gloas.
    (holds : PaymentFacts middle gloas)
    -- The slot step takes `middle` to `next`.
    (computed : advanceSlot config checks middle = .ok next)
    -- That step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch that it ends is the one after the epoch of the slot.
    (following : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch middle).toNat)
    -- The quorum read on `middle` is at most the weight at `x` plus the stake of the voters.
    (reaches : ∀ quorum, getBuilderPaymentQuorumThreshold middle = .ok quorum →
      quorum.toNat ≤ x.slotPaymentWeight slot + Models.stake balance voters) :
    -- The slot step releases the payments of a list that holds the slot.
    ∃ released, PaymentRelease middle next gloas released ∧ slot ∈ released := by
  obtain ⟨quorum, released, quorumOk, release, pays⟩ := advanceSlot_paymentRelease_iff gloas
    positive holds.covered.parentFresh holds.funded holds.genesis computed ends following
  -- The new voters bring the weight of the payment up to the quorum.
  have bound := run.slotPaymentWeight_ge slot apart gloasStart started funded voters balance
    unflagged flagged sameSlot balanceLe
  have enough := reaches quorum quorumOk
  exact ⟨released, release, pays.mpr (by omega)⟩

/-! ## The payment until a step queues or cancels it -/

section Settlement

variable {fork : Fork} {gloas : .glamsterdam ≤ fork}

/-- The window holds the payment of a slot, with this withdrawal and this proposer. -/
private def PaymentOwed (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (slot : Slot)
    (withdrawal : BuilderPendingWithdrawal) (proposer : ValidatorIndex) : Prop :=
  ∃ position, slotPaymentPosition state slot = some position ∧
    (paymentAt state gloas position.toNat).withdrawal = withdrawal ∧
    (paymentAt state gloas position.toNat).proposerIndex = proposer

variable {slot : Slot} {withdrawal : BuilderPendingWithdrawal} {proposer : ValidatorIndex}

/-- A step that keeps the slot, and the withdrawal and proposer of the payment, keeps it owed. -/
private theorem PaymentOwed.of_read {state after : BeaconState preset fork}
    -- The payment is owed at `state`.
    (owed : PaymentOwed state gloas slot withdrawal proposer)
    -- The slot stays.
    (slotEq : after.slot = state.slot)
    -- At the position of the slot, the withdrawal stays.
    (read : ∀ position, slotPaymentPosition state slot = some position →
      (paymentAt after gloas position.toNat).withdrawal =
          (paymentAt state gloas position.toNat).withdrawal ∧
        -- The proposer stays too.
        (paymentAt after gloas position.toNat).proposerIndex =
          (paymentAt state gloas position.toNat).proposerIndex) :
    -- The payment is owed at `after`.
    PaymentOwed after gloas slot withdrawal proposer := by
  obtain ⟨position, located, paid, named⟩ := owed
  obtain ⟨samePaid, sameNamed⟩ := read position located
  exact ⟨position, (slotPaymentPosition_congr slotEq slot).trans located, samePaid.trans paid,
    sameNamed.trans named⟩

/-- A step that keeps the builder fields keeps the payment owed. -/
private theorem PaymentOwed.of_frame {state after : BeaconState preset fork}
    (owed : PaymentOwed state gloas slot withdrawal proposer) (frame : BuilderFrame state after) :
    PaymentOwed after gloas slot withdrawal proposer :=
  owed.of_read frame.slot fun position _ => by simp only [frame.paymentAt, and_self]

/-- An owed payment with an amount is in the window, and its withdrawal pays the slot. -/
private theorem PaymentOwed.inWindow {state : BeaconState preset fork}
    (owed : PaymentOwed state gloas slot withdrawal proposer) (amount : 0 < withdrawal.amount) :
    PaymentInWindow state gloas slot ∧ openWithdrawal state gloas slot = withdrawal := by
  obtain ⟨position, located, rfl, -⟩ := owed
  exact ⟨⟨position, located, amount⟩, by simp only [openWithdrawal, located, amount, ↓reduceIte]⟩

/-- Steps inside a block that keep a payment owed, unless they slash its proposer. -/
private structure KeepsOwed (gloas : .glamsterdam ≤ fork) (slot : Slot)
    (withdrawal : BuilderPendingWithdrawal) (proposer : ValidatorIndex)
    (state after : BeaconState preset fork) : Prop where
  -- No step clears a slashed flag.
  slashed : SlashedPersistence state after
  -- No step brings the payment back into the window.
  window : PaymentInWindow after gloas slot → PaymentInWindow state gloas slot
  -- The payment stays owed.
  owes : PaymentOwed state gloas slot withdrawal proposer →
    PaymentOwed after gloas slot withdrawal proposer ∨
    -- Otherwise the steps slash the proposer, and the payment leaves the window.
    (slashedFlagAt after proposer.toNat = some true ∧
      slashedFlagAt state proposer.toNat ≠ some true ∧ ¬ PaymentInWindow after gloas slot)

/-- Two runs of steps that each keep a payment owed, or cancel it, compose. -/
private theorem KeepsOwed.trans {first second third : BeaconState preset fork}
    (one : KeepsOwed gloas slot withdrawal proposer first second)
    (two : KeepsOwed gloas slot withdrawal proposer second third) :
    KeepsOwed gloas slot withdrawal proposer first third where
  slashed := one.slashed.trans two.slashed
  window := one.window ∘ two.window
  owes owed := by
    rcases one.owes owed with kept | ⟨marked, fresh, gone⟩
    · exact (two.owes kept).imp_right fun ⟨marked, fresh, gone⟩ =>
        ⟨marked, fresh ∘ one.slashed.slashedFlagAt_true, gone⟩
    · exact .inr ⟨two.slashed.slashedFlagAt_true marked, fresh, gone ∘ two.window⟩

/-- Keeping the slot, the slashed flags and each payment's withdrawal and proposer keeps it owed. -/
private theorem KeepsOwed.of_read {state after : BeaconState preset fork}
    (slashed : SlashedPersistence state after) (slotEq : after.slot = state.slot)
    (read : ∀ position, (paymentAt after gloas position).withdrawal =
        (paymentAt state gloas position).withdrawal ∧
      (paymentAt after gloas position).proposerIndex =
        (paymentAt state gloas position).proposerIndex) :
    KeepsOwed gloas slot withdrawal proposer state after where
  slashed := slashed
  window := by
    rintro ⟨position, located, amount⟩
    exact ⟨position, (slotPaymentPosition_congr slotEq slot).symm.trans located,
      (read position.toNat).1 ▸ amount⟩
  owes owed := .inl (owed.of_read slotEq fun position _ => read position.toNat)

/-- The empty run of steps keeps every payment owed. -/
private theorem KeepsOwed.refl (state : BeaconState preset fork) :
    KeepsOwed gloas slot withdrawal proposer state state :=
  .of_read (.refl state) rfl fun _ => ⟨rfl, rfl⟩

/-- A step that keeps the builder fields and every slashed flag keeps each payment owed. -/
private theorem KeepsOwed.of_frame {state after : BeaconState preset fork}
    (slashed : SlashedPersistence state after) (frame : BuilderFrame state after) :
    KeepsOwed gloas slot withdrawal proposer state after :=
  .of_read slashed frame.slot fun position => by simp only [frame.paymentAt, and_self]

/-- Slashing a slashable validator keeps a payment owed, unless it is the proposer. -/
private theorem KeepsOwed.of_slashValidator {state after : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    (computed : slashValidator config state index = .ok after) :
    KeepsOwed gloas slot withdrawal proposer state after := by
  have frame := frame_slashValidator computed
  have persists : SlashedPersistence state after := .of_frame frame.toBlockFrame.toFrame
  have slotEq := (payloadInputs_slashValidator computed).slot
  have positions := slotPaymentPosition_congr slotEq slot
  have read : ∀ position, paymentAt after gloas position =
      if (paymentAt state gloas position).proposerIndex = index then .empty
      else paymentAt state gloas position := fun position => by
    have payments : after.builderPendingPayments gloas =
        (cancelProposerPayments state gloas index).builderPendingPayments gloas :=
      slashValidator_payments gloas computed
    rw [← paymentAt_cancelProposerPayments]
    simp only [paymentAt, payments]
  refine ⟨persists, ?_, ?_⟩
  · rintro ⟨position, located, amount⟩
    refine ⟨position, positions.symm.trans located, ?_⟩
    rw [read] at amount
    split at amount
    · exact absurd amount (by decide)
    · exact amount
  · rintro ⟨position, located, paid, named⟩
    by_cases same : proposer = index
    · refine .inr ⟨?_, ?_, ?_⟩
      · have flag := (slashValidator_slashedFlag computed).1
        subst same
        obtain ⟨later, laterOk, set⟩ : ∃ later, getValidator after proposer = .ok later ∧
            later.slashed = true := by
          unfold slashedFlag at flag
          cases stored : getValidator after proposer with
          | error => rw [stored] at flag; cases flag
          | ok later => rw [stored] at flag; exact ⟨later, rfl, Except.ok.inj flag⟩
        exact Option.map_eq_some_iff.mpr ⟨later, getValidator_eq_ok_iff.mp laterOk, set⟩
      · subst same
        rw [slashedFlagAt, getValidator_eq_ok_iff.mp found]
        intro set
        simp [isSlashableValidator, Option.some.inj set] at slashable
      · rintro ⟨other, atOther, amount⟩
        rw [positions, located] at atOther
        cases atOther
        rw [read, ite_eq_left (named.trans same)] at amount
        exact absurd amount (by decide)
    · refine .inl ⟨position, positions.trans located, ?_⟩
      rw [read, ite_eq_right (named ▸ same)]
      exact ⟨paid, named⟩

/-- From Gloas, the operations of a block keep a payment owed, unless they slash its proposer. -/
private theorem KeepsOwed.of_operations {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    KeepsOwed gloas slot withdrawal proposer state after := by
  obtain ⟨ops, rfl⟩ := processOperations_steps_of_gloas gloas computed
  rw [ops.result_eq_changed]
  have fold := fun {α : Type} {step : BeaconState preset fork → α → Except TransitionError _}
      {items : List α} {first last : BeaconState preset fork}
      (each : ∀ s x t, step s x = .ok t → KeepsOwed gloas slot withdrawal proposer s t)
      (ok : items.foldlM step first = .ok last) =>
    foldlM_ok_rel (KeepsOwed gloas slot withdrawal proposer) KeepsOwed.refl KeepsOwed.trans each ok
  refine (fold (fun _ _ _ ok => ?_) ops.proposerSlashedOk).trans <|
    (fold (fun _ _ _ ok => ?_) ops.attesterSlashedOk).trans <|
    (fold (fun _ _ _ ok => ?_) ops.attestedOk).trans <|
    (fold (fun _ _ _ ok => ?_) ops.exitedOk).trans <|
    fold (fun _ _ _ ok => ?_) ops.changedOk
  · obtain ⟨run, rfl⟩ := processProposerSlashing_steps ok
    exact .of_slashValidator run.proposerOk run.slashable run.nextOk
  · exact foldlM_slashIfSlashable_rel (KeepsOwed gloas slot withdrawal proposer) KeepsOwed.refl
      KeepsOwed.trans
      (fun found slashable slashedOk => .of_slashValidator found slashable slashedOk)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
  · exact .of_read (.of_frame (frame_processAttestation ok)) (frame_processAttestation ok).slot
      fun position => ⟨paymentAt_processAttestation_withdrawal ok position,
        paymentAt_processAttestation_proposerIndex ok position⟩
  · exact .of_frame (.of_frame (frame_processVoluntaryExit ok).toFrame)
      (builderFrame_initiateValidatorExit (processVoluntaryExit_initiates ok))
  · have persists := SlashedPersistence.of_frame (frame_processBlsToExecutionChange ok).toFrame
    obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
    exact .of_frame persists (builderFrame_setValidator run.nextOk)

/-- From Gloas, the parent payload keeps a payment owed, or queues its withdrawal. -/
private theorem PaymentOwed.processParentExecutionPayload {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    -- The withdrawal has a positive amount.
    (amount : 0 < withdrawal.amount)
    -- The epoch has one slot or more, and the window of two epochs fits in 64 bits.
    (bounds : 1 ≤ preset.SLOTS_PER_EPOCH.toNat ∧ 2 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The payment is owed at `state`.
    (owed : PaymentOwed state gloas slot withdrawal proposer)
    -- The step of the parent payload takes `state` to `after`.
    (computed : Consensus.processParentExecutionPayload config checks state gloas body =
      .ok after) :
    -- Either the payment stays owed.
    PaymentOwed after gloas slot withdrawal proposer ∨
      -- Or the payment is that of the parent, and the payload queues its withdrawal alone.
      (slot = state.latestBlockHeader.slot ∧
        (after.builderPendingWithdrawals gloas).data.toList =
          (state.builderPendingWithdrawals gloas).data.toList ++ [withdrawal]) := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, _, _, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, -, rfl⟩
  · exact .inl owed
  -- The requests keep the payments and the queue.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  obtain ⟨slotEq, payments, withdrawals, -⟩ := builderRequests_paymentFields buildersOk exitsOk
  have settledSlot : settled.slot = state.slot := by rw [settleParentPayment_eq settledOk]
  have keep : PaymentOwed settled gloas slot withdrawal proposer →
      PaymentOwed exited gloas slot withdrawal proposer := fun held =>
    held.of_read (slotEq.trans frame.slot) fun position _ => by
      simp only [paymentAt, payments, frame.payments, and_self]
  have queue : exited.builderPendingWithdrawals = settled.builderPendingWithdrawals :=
    withdrawals.trans frame.withdrawals
  obtain ⟨position, located, paid, named⟩ := owed
  unfold settleParentPayment at settledOk
  split at settledOk
  · rename_i index parent
    obtain ⟨inside, set, queued⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp settledOk)
    by_cases same : position = index
    · -- The settled payment is that of the slot.
      subst same
      refine .inr ⟨slotPaymentPosition_injective bounds located parent, ?_⟩
      change (exited.builderPendingWithdrawals gloas).data.toList = _
      rw [queue, queued]
      rw [paymentAt_of_lt inside] at paid
      simp only [paid, amount, ↓reduceIte]
    · refine .inl (keep ⟨position, (slotPaymentPosition_congr settledSlot slot).trans located, ?_⟩)
      rw [paymentAt_set set, ite_eq_right fun equal => same (UInt64.toNat_inj.mp equal)]
      exact ⟨paid, named⟩
  · dsimp only at settledOk
    split at settledOk <;> cases settledOk <;> exact .inl (keep ⟨position, located, paid, named⟩)

/-- From Gloas, a block after the slot keeps a payment owed, unless it queues or cancels it. -/
private theorem PaymentOwed.processBlock {engine : ExecutionEngine preset fork}
    {state after parented : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The withdrawal has a positive amount.
    (amount : 0 < withdrawal.amount)
    -- The epoch has one slot or more, and the window of two epochs fits in 64 bits.
    (bounds : 1 ≤ preset.SLOTS_PER_EPOCH.toNat ∧ 2 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The payment is owed at `state`.
    (owed : PaymentOwed state gloas slot withdrawal proposer)
    -- The block is after the slot of the payment.
    (started : slot < state.slot)
    -- The block takes `state` to `after`.
    (computed : Consensus.processBlock config checks engine state block = .ok after)
    -- Its step of the parent payload takes `state` to `parented`.
    (parentOk : Consensus.processParentExecutionPayload config checks state gloas block.body =
      .ok parented) :
    -- Either the payment stays owed.
    PaymentOwed after gloas slot withdrawal proposer ∨
      -- Or the payment is that of the parent, and the parent payload queues its withdrawal.
      (slot = state.latestBlockHeader.slot ∧
        (parented.builderPendingWithdrawals gloas).data.toList =
          (state.builderPendingWithdrawals gloas).data.toList ++ [withdrawal]) ∨
      -- Or the block slashes the proposer, which was not slashed before it.
      (slashedFlagAt after proposer.toNat = some true ∧
        slashedFlagAt state proposer.toNat ≠ some true ∧
        -- The payment then leaves the window.
        ¬ PaymentInWindow after gloas slot) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  obtain rfl : run.input.parented = parented :=
    Except.ok.inj ((run.input.parentedOk gloas).symm.trans parentOk)
  rcases owed.processParentExecutionPayload amount bounds parentOk with kept | queued
  rotate_left
  · exact .inr (.inl queued)
  obtain ⟨execution, -, revealedOk⟩ := run.exists_execution bellatrix
  have withdrawnOk := execution.withdrawnOk (Nat.le_trans (by decide) gloas)
  have parentSlot := (payloadInputs_processParentExecutionPayload parentOk).slot
  -- The header, the withdrawals and the bid keep the payment of each older slot.
  have headed : PaymentOwed run.input.headed gloas slot withdrawal proposer ∧
      run.input.headed.slot = state.slot := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq run.input.headedOk
    rw [same]
    exact ⟨kept, parentSlot⟩
  have withdrawnSlot := (payloadInputs_processWithdrawals withdrawnOk).slot
  have withdrawn : PaymentOwed execution.withdrawn gloas slot withdrawal proposer :=
    headed.1.of_read withdrawnSlot fun position _ => by
      simp only [paymentAt, processWithdrawals_payments gloas withdrawnOk, and_self]
  have other : slot ≠ execution.withdrawn.slot := by
    rw [withdrawnSlot, headed.2]
    exact UInt64.ne_of_lt started
  have bidded : PaymentOwed execution.result gloas slot withdrawal proposer :=
    withdrawn.of_read (payloadInputs_processExecutionPayloadBid (execution.bidOk gloas)).slot
      fun position located => by
        simp only [paymentAt_processExecutionPayloadBid_of_ne (execution.bidOk gloas) other located,
          and_self]
  have voted : PaymentOwed run.input.voted gloas slot withdrawal proposer := by
    have revealed : BuilderFrame execution.result run.input.revealed := by
      obtain ⟨_, same⟩ := processRandao_eq revealedOk
      rw [same]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have frame : BuilderFrame run.input.revealed run.input.voted := by
      by_cases early : fork < .heze
      · obtain ⟨_, _, rest⟩ := processEth1Data_eq (run.input.votedOk early)
        rw [← rest]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [run.input.votedSkipped (Nat.le_of_not_lt early)]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (bidded.of_frame revealed).of_frame frame
  have synced := run.syncedOk altair
  have first : SlashedPersistence state run.input.voted :=
    .of_frame (frame_operationsInput (.of_run run.input)).toFrame
  have last : KeepsOwed gloas slot withdrawal proposer run.input.voted run.result :=
    (KeepsOwed.of_operations run.operatedOk).trans
      (.of_frame (.of_frame (frame_processSyncAggregate synced).toFrame)
        (builderFrame_processSyncAggregate synced))
  exact (last.owes voted).imp_right fun ⟨marked, fresh, gone⟩ =>
    .inr ⟨marked, fresh ∘ first.slashedFlagAt_true, gone⟩

/-- From Gloas, a slot step keeps a payment owed while its epoch is in the window. -/
private theorem PaymentOwed.advanceSlot {state after : BeaconState preset fork}
    (bounds : 1 ≤ preset.SLOTS_PER_EPOCH.toNat ∧ 2 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (owed : PaymentOwed state gloas slot withdrawal proposer) (started : slot < state.slot)
    (computed : Consensus.advanceSlot config checks state = .ok after)
    (recent : (getCurrentEpoch after).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1) :
    PaymentOwed after gloas slot withdrawal proposer := by
  obtain ⟨next, cached, sum, -, cachedFrame, ⟨inside, rfl⟩ |
    ⟨boundary, pending, paid, -, before, paidOk, tail⟩⟩ :=
      advanceSlot_builderSplit (gloas := gloas) computed
  · obtain ⟨position, located, read⟩ := owed.of_frame cachedFrame
    refine ⟨position, ?_, read⟩
    rw [← located]
    refine slotPaymentPosition_congr_epoch ?_ slot
    rw [cachedFrame.slot]
    exact nextSlot_epoch_of_inside sum inside
  -- At a new epoch, the payment moves from the second half of the window to the first.
  obtain ⟨-, -, -, shifted⟩ := processBuilderPendingPayments_spec paidOk
  obtain ⟨position, located, read⟩ := (owed.of_frame cachedFrame).of_frame before
  have pendingSlot : pending.slot = state.slot := before.slot.trans cachedFrame.slot
  refine PaymentOwed.of_frame ?_ tail
  have moved := nextSlot_epoch_of_boundary sum boundary
  have afterSlot : after.slot = next := tail.slot
  rw [getCurrentEpoch_toNat, afterSlot, moved] at recent
  simp only [computeEpochAtSlot, UInt64.toNat_div] at recent
  have older := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp started))
  have same : slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
    Nat.le_antisymm older (Nat.le_of_succ_le_succ recent)
  have old := slotPaymentPosition_map_toNat bounds pending slot
  rw [located, pendingSlot, ite_eq_left same] at old
  have new := slotPaymentPosition_map_toNat bounds { paid with slot := next } slot
  rw [show ({ paid with slot := next } : BeaconState preset fork).slot = next from rfl, moved,
    same, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)),
    ite_eq_left (Nat.add_sub_cancel _ _).symm] at new
  obtain ⟨landed, found, atOffset⟩ := Option.map_eq_some_iff.mp new
  refine ⟨landed, found, ?_⟩
  have shift := paymentAt_shiftPayments_early (after := { paid with slot := next })
    (position := landed.toNat) shifted (by rw [atOffset]; exact Nat.mod_lt _ bounds.1)
  have source : landed.toNat + preset.SLOTS_PER_EPOCH.toNat = position.toNat := by
    rw [atOffset, Option.some.inj old, Nat.add_comm]
  rw [shift, source]
  exact read

/-- A slot that a step releases stands at the same place as its withdrawal in the lists. -/
private theorem mem_zip_append_map {released more : List Slot}
    {queued : List BuilderPendingWithdrawal} {pays : Slot → BuilderPendingWithdrawal}
    -- The lists before the step have the same length.
    (same : released.length = queued.length)
    -- The step releases the slot.
    (now : slot ∈ more) :
    (slot, pays slot) ∈ (released ++ more).zip (queued ++ more.map pays) := by
  rw [List.zip_append same]
  refine List.mem_append_right _ ?_
  have pairs := List.zip_map' (f := id) (g := pays) (l := more)
  rw [List.map_id] at pairs
  rw [pairs]
  exact List.mem_map.mpr ⟨slot, now, rfl⟩

/-- What steps from `first` to `last` do to a payment owed at `first`, by their lists. -/
private inductive PaymentOutcome (gloas : .glamsterdam ≤ fork) (slot : Slot)
    (withdrawal : BuilderPendingWithdrawal) (proposer : ValidatorIndex)
    (first last : BeaconState preset fork) (released : List Slot)
    (queued : List BuilderPendingWithdrawal) : Prop
  /-- They release the payment and queue its withdrawal, at the same place of the two lists. -/
  | paid (paired : (slot, withdrawal) ∈ released.zip queued)
  /-- They keep it owed. -/
  | owed (held : PaymentOwed last gloas slot withdrawal proposer)
  /-- They slash its proposer, and the payment closes with no release. -/
  | cancelled (marked : slashedFlagAt last proposer.toNat = some true)
      (fresh : slashedFlagAt first proposer.toNat ≠ some true) (unpaid : slot ∉ released)
      (closed : ¬ PaymentOpen last gloas slot)

/-- One more step extends the outcome, by what it does to a payment that it does not release. -/
private theorem PaymentOutcome.step {first second after : BeaconState preset fork}
    {released more : List Slot} {queued : List BuilderPendingWithdrawal}
    -- The withdrawal has a positive amount.
    (amount : 0 < withdrawal.amount)
    -- The last step starts after the slot of the payment.
    (started : slot < second.slot)
    -- Steps lead from `first` to `second`.
    (run : PaymentRun first gloas second released queued)
    -- One more step leads to `after`.
    (step : PaymentStep second after gloas more)
    -- The steps clear no slashed flag.
    (before : SlashedPersistence first second)
    -- Neither does the last one.
    (later : SlashedPersistence second after)
    -- The outcome of the steps to `second` is known.
    (known : PaymentOutcome gloas slot withdrawal proposer first second released queued)
    -- An owed payment that the last step does not release stays owed.
    (effect : PaymentOwed second gloas slot withdrawal proposer → slot ∉ more →
      PaymentOwed after gloas slot withdrawal proposer ∨
        -- Otherwise the last step slashes the proposer, and the payment closes.
        (slashedFlagAt after proposer.toNat = some true ∧
          slashedFlagAt second proposer.toNat ≠ some true ∧ ¬ PaymentOpen after gloas slot)) :
    -- The outcome holds for all the steps, with both lists extended.
    PaymentOutcome gloas slot withdrawal proposer first after (released ++ more)
      (queued ++ more.map (openWithdrawal second gloas)) := by
  rcases known with paired | held | ⟨marked, fresh, unpaid, closed⟩
  · exact .paid (by rw [List.zip_append run.length_eq]; exact List.mem_append_left _ paired)
  · obtain ⟨window, pays⟩ := held.inWindow amount
    by_cases now : slot ∈ more
    · exact .paid (pays ▸ mem_zip_append_map run.length_eq now)
    rcases effect held now with kept | ⟨marked, fresh, closed⟩
    · exact .owed kept
    refine .cancelled marked (fresh ∘ before.slashedFlagAt_true) ?_ closed
    -- A payment that an earlier step released is closed, so the owed one is not released.
    exact fun member => (List.mem_append.mp member).elim
      (fun old => run.closed slot old (.inl window)) now
  · refine .cancelled (later.slashedFlagAt_true marked) fresh ?_
      (step.keepsClosed closed started)
    exact fun member => (List.mem_append.mp member).elim unpaid
      fun now => closed (step.opened slot now)

/-- Slots and blocks after the slot, up to the end of the next epoch, have one of the outcomes. -/
private theorem PaymentOwed.paymentChain {first last : BeaconState preset fork}
    {released : List Slot}
    {queued : List BuilderPendingWithdrawal}
    -- The withdrawal has a positive amount.
    (amount : 0 < withdrawal.amount)
    -- The epoch has one slot or more, and the window of two epochs fits in 64 bits.
    (bounds : 1 ≤ preset.SLOTS_PER_EPOCH.toNat ∧ 2 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The payment is owed at `first`.
    (owed : PaymentOwed first gloas slot withdrawal proposer)
    -- The run starts after the slot of the payment.
    (started : slot < first.slot)
    -- Slots and blocks lead from `first` to `last`.
    (chain : PaymentChain config checks ⟨fork, first⟩ ⟨fork, last⟩ released queued)
    -- The run ends at most one epoch after the slot.
    (recent : (getCurrentEpoch last).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1) :
    -- The payment is released, stays owed, or is cancelled by a slashing.
    PaymentOutcome gloas slot withdrawal proposer first last released queued := by
  suffices holds : ∀ {last : ForkedBeaconState preset} {released : List Slot}
      {queued : List BuilderPendingWithdrawal},
      PaymentChain config checks ⟨fork, first⟩ last released queued →
      ∀ {after : BeaconState preset fork}, last = ⟨fork, after⟩ →
        SlashedPersistence first after ∧ first.slot ≤ after.slot ∧
          ((getCurrentEpoch after).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1 →
            PaymentOutcome gloas slot withdrawal proposer first after released queued) from
    (holds chain rfl).2.2 recent
  intro last released queued chain
  induction chain with
  | refl =>
    intro after same
    cases same
    exact ⟨.refl _, UInt64.le_refl _, fun _ => .owed owed⟩
  | @slot middle second advanced third _ _ _ _ reach advancedOk release _ closes upgraded ih =>
    intro after same
    subst same
    -- The fork of the chain stays the same, so the upgrades after the slot change nothing.
    have early := reach.fork_le
    have late := processUpgrades_fork_le upgraded
    obtain rfl : middle = fork := Fork.ctorIdx_injective (Nat.le_antisymm late early)
    have persists : SlashedPersistence second after :=
      (Step.slot (before := ⟨_, second⟩) (after := ⟨_, after⟩)
        (bind_ok_iff.mpr ⟨advanced, advancedOk, upgraded⟩)).slashedPersistence
    cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
    obtain ⟨before, forward, known⟩ := ih rfl
    have step := PaymentStep.of_release release closes
    have startedHere := UInt64.lt_of_lt_of_le started forward
    refine ⟨before.trans persists, UInt64.le_trans forward step.forward, fun recent => ?_⟩
    have older : (getCurrentEpoch second).toNat ≤ (getCurrentEpoch advanced).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp step.forward)
    exact (known (Nat.le_trans older recent)).step amount startedHere (reach.paymentRun gloas)
      step before persists fun held _ =>
        .inl (held.advanceSlot bounds startedHere advancedOk recent)
  | @block _ second parented third _ more _ _ engine block reach processed parentOk release sub
      paid closes ih =>
    intro after same
    cases same
    obtain ⟨before, forward, known⟩ := ih rfl
    have step := PaymentStep.of_release_trans release paid closes
    have frame := frame_processBlock processed
    have persists := SlashedPersistence.of_frame frame
    have startedHere := UInt64.lt_of_lt_of_le started forward
    refine ⟨before.trans persists, UInt64.le_trans forward step.forward, fun recent => ?_⟩
    refine (known (by rw [← frame.epochs.1]; exact recent)).step amount startedHere
      (reach.paymentRun gloas) step before persists fun held unpaid => ?_
    rcases held.processBlock amount bounds startedHere processed parentOk with
      kept | ⟨atParent, queue⟩ | ⟨marked, fresh, gone⟩
    · exact .inl kept
    · -- The parent payload queues one withdrawal, so it releases the slot of the parent.
      have one := congrArg List.length (List.append_cancel_left (release.queue.symm.trans queue))
      rw [List.length_map] at one
      exact absurd (sub.eq_of_length one ▸ List.mem_singleton.mpr atParent) unpaid
    · refine .inr ⟨marked, fresh, ?_⟩
      rintro (window | ⟨atHeader, -⟩)
      · exact gone window
      -- The latest block is now the block itself, which is after the slot.
      · obtain ⟨atSlot, -, -⟩ := processBlock_parentRoot processed
        obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock processed
        rw [atHeader, header] at startedHere
        exact UInt64.lt_irrefl _ (atSlot ▸ startedHere)

end Settlement

/-- From Gloas, a payment at quorum is released once, or a slashing of its proposer cancels it. -/
theorem Run.slotPaymentReleasedOnce_or_cancelled_of_quorum
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Gloas or later.
    {fork : Fork} {gloas : .glamsterdam ≤ fork} {first middle next : BeaconState preset fork}
    -- A run in that fork goes from `first` to `middle`, and `slot` is the slot of the payment.
    (run : Run config checks ⟨fork, first⟩ ⟨fork, middle⟩) (slot : Slot)
    -- The run starts after the slot, so no block of the run writes the bid of the slot.
    (started : slot < first.slot)
    -- At the start of the run, the payment has a positive amount.
    (funded : PaymentInWindow first gloas slot)
    -- `proposer` is the proposer that the payment names.
    {proposer : ValidatorIndex} (named : ∀ position,
      slotPaymentPosition first slot = some position →
        (paymentAt first gloas position.toNat).proposerIndex = proposer)
    -- Take some voters, and a balance for each of them.
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat)
    -- At `first`, each voter is in the registry with no flag in the epoch of the slot.
    (unflagged : ∀ i ∈ voters,
      (⟨fork, first⟩ : ForkedBeaconState preset).slotEpochFlags slot i = some 0)
    -- At `middle`, each voter has a flag in the epoch of the slot.
    (flagged : ∀ i ∈ voters, ∃ flags,
      (⟨fork, middle⟩ : ForkedBeaconState preset).slotEpochFlags slot i = some flags ∧ flags ≠ 0)
    -- Each vote of a voter in a block of the run, for a slot of that epoch, is for that slot.
    (sameSlot : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ data, (i, data) ∈ step.votes →
        computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It is at the slot, and for the block of the slot, read before the block.
        data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true)
    -- Before each step of the run, each voter's effective balance is at least its given bound.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- The facts on the payments hold at `first`, as on every chain from Gloas.
    (holds : PaymentFacts first gloas)
    -- The registry of validators holds at most `2^40` entries at `middle`.
    (validatorsFit : middle.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most `2^40` entries at `middle`.
    (buildersFit : (middle.builders gloas).data.size ≤ 2 ^ 40)
    -- The slot step takes `middle` to `next`.
    (computed : advanceSlot config checks middle = .ok next)
    -- That step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch that it ends is the one after the epoch of the slot.
    (following : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch middle).toNat)
    -- The quorum read on `middle` is at most the weight at `first` plus the stake of the voters.
    (reaches : ∀ quorum, getBuilderPaymentQuorumThreshold middle = .ok quorum → quorum.toNat ≤
      (⟨fork, first⟩ : ForkedBeaconState preset).slotPaymentWeight slot +
        Models.stake balance voters) :
    -- Any slots and blocks from `first` to `middle` release the payments of a list.
    ∀ released queued, PaymentChain config checks ⟨fork, first⟩ ⟨fork, middle⟩ released queued →
      -- The slot step to `next` releases the payments of another list.
      ∃ more, PaymentRelease middle next gloas more ∧
      -- That list holds exactly the slots whose payments reach the quorum.
      (∀ other, other ∈ more ↔ ReachesQuorum config checks middle gloas other) ∧
      -- The payment is closed at `next`, so no later step releases it.
      ¬ PaymentOpen next gloas slot ∧
      -- Either the steps release the payment once, and queue the withdrawal read at `first`.
      --
      -- The slot and that withdrawal are at the same place of the two lists.
      (((released ++ more).count slot = 1 ∧
          (slot, openWithdrawal first gloas slot) ∈
            (released ++ more).zip (queued ++ more.map (openWithdrawal middle gloas))) ∨
      -- Or no step releases it, and the proposer is slashed at `middle`.
        (slot ∉ released ++ more ∧ slashedFlagAt middle proposer.toNat = some true ∧
          -- A proposer slashing or an attester slashing in a block of the run names the proposer.
          ∃ u w, ∃ step : Step config checks u w, run.Contains step ∧
            step.SlashingNames proposer.toNat)) := by
  have bounds := positive.slotsPerEpoch_bounds
  have facts := PaymentFacts.chainSteps positive twoSlots run.chainSteps holds validatorsFit
    buildersFit
  intro released queued chain
  obtain ⟨more, release, closes, -, pays⟩ := advanceSlot_release positive facts.covered.parentFresh
    facts.funded facts.genesis computed
  have step := PaymentStep.of_release release closes
  have whole := (chain.paymentRun gloas).step step
  obtain ⟨position, located, amount⟩ := funded
  have owed :
      PaymentOwed first gloas slot (paymentAt first gloas position.toNat).withdrawal proposer :=
    ⟨position, located, rfl, named position located⟩
  rw [(owed.inWindow amount).2]
  refine ⟨more, release, pays ends, ?_⟩
  -- A payment in the list of the steps is released once, and closed after them.
  have once : slot ∈ released ++ more → ¬ PaymentOpen next gloas slot ∧
      (released ++ more).count slot = 1 := fun member =>
    ⟨whole.closed slot member, List.count_eq_one_of_mem whole.nodup member⟩
  rcases owed.paymentChain amount bounds started chain following.ge with
    paired | held | ⟨marked, fresh, unpaid, closed⟩
  · obtain ⟨shut, count⟩ := once (List.mem_append_left _ (List.of_mem_zip paired).1)
    refine ⟨shut, .inl ⟨count, ?_⟩⟩
    rw [List.zip_append (chain.paymentRun gloas).length_eq]
    exact List.mem_append_left _ paired
  · -- No block settled the payment, so the votes bring its weight to the quorum.
    obtain ⟨⟨atMiddle, found, stays⟩, withdraws⟩ := held.inWindow amount
    have still : 0 < (⟨fork, middle⟩ : ForkedBeaconState preset).slotPaymentAmount slot := by
      simp only [ForkedBeaconState.slotPaymentAmount, gloas, ↓reduceDIte, found]
      exact UInt64.lt_iff_toNat_lt.mp stays
    have bound := run.slotPaymentWeight_ge slot apart gloas started still voters balance
      unflagged flagged sameSlot balanceLe
    obtain ⟨quorum, quorumOk, enough⟩ :=
      advanceSlot_reachesQuorum_iff (gloas := gloas) computed ends following
    have now : slot ∈ more :=
      (pays ends slot).mpr (enough.mpr (Nat.le_trans (reaches quorum quorumOk) bound))
    obtain ⟨shut, count⟩ := once (List.mem_append_right _ now)
    exact ⟨shut, .inl ⟨count,
      withdraws ▸ mem_zip_append_map (chain.paymentRun gloas).length_eq now⟩⟩
  · have forward := UInt64.le_iff_toNat_le.mpr (slot_le_of_chainSteps run.chainSteps)
    have later : slot < middle.slot := UInt64.lt_of_lt_of_le started forward
    refine ⟨step.keepsClosed closed later, .inr ⟨?_, marked, ?_⟩⟩
    · exact fun member => (List.mem_append.mp member).elim unpaid
        fun now => closed (step.opened slot now)
    · exact (run.slashed_of_slashed marked).resolve_left fresh

end EthLib.Consensus
