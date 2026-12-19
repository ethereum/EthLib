module

public import EthLib.Consensus.Proofs.DirectSafety.BalanceSources
public import EthLib.Consensus.Proofs.DirectSafety.ChurnBounds
public import EthLib.Consensus.Proofs.DirectSafety.Identity
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.DepositCarry
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.ActivationReserve
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.DirectSafety.Provenance
import EthLib.Consensus.Proofs.Transition.AttesterSlashingAccepted
import Batteries.Data.UInt

/-!
# Source bounds over a selected execution interval

The replay below executes the concrete transition passes and records their inputs and results.

It records positive changes per validator, so transfers cannot cancel losses or gains elsewhere.

No caller supplies the amount of a source or an accounting cap.

The source bounds retain the initial queues, scores and balances needed by arbitrary intervals.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

noncomputable section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

inductive BalanceSource where
  | rewards | penalties | inactivity | slashings | deposits | consolidations
  | withdrawals | sync | excess | crossing
  deriving DecidableEq

structure BalanceEvent (preset : Preset) where
  source : BalanceSource
  before : ForkedBeaconState preset
  after : ForkedBeaconState preset
  creditLimit : Nat
  debitLimit : Nat

def BalanceEvent.credits (event : BalanceEvent preset) : Nat :=
  ∑ i ∈ Finset.range event.after.state.balances.data.size,
    (actualBalanceAt event.after i - actualBalanceAt event.before i)

def BalanceEvent.debits (event : BalanceEvent preset) : Nat :=
  ∑ i ∈ Finset.range event.before.state.balances.data.size,
    (actualBalanceAt event.before i - actualBalanceAt event.after i)

abbrev BalanceReplay (preset : Preset) (fork : Fork) :=
  BeaconState preset fork × List (BalanceEvent preset)

/-- Replay a pass and charge its protocol-computed limits, not its observed balance difference. -/
def recordBalance {fork : Fork} (source : BalanceSource)
    (limits : BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (pre : BalanceReplay preset fork) : Except TransitionError (BalanceReplay preset fork) := do
  let (credit, debit) ← limits pre.1
  let post ← action pre.1
  return (post, pre.2 ++ [{ source
                            before := ⟨fork, pre.1⟩
                            after := ⟨fork, post⟩
                            creditLimit := credit
                            debitLimit := debit }])

def carryBalance {fork : Fork}
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (pre : BalanceReplay preset fork) : Except TransitionError (BalanceReplay preset fork) := do
  return (← action pre.1, pre.2)

/-- Separate the reward and penalty updates even when the concrete pass interleaves them. -/
def replayDeltas {fork : Fork} (penaltySource : BalanceSource)
    (deltas : RewardsAndPenalties) (pre : BalanceReplay preset fork) :
    Except TransitionError (BalanceReplay preset fork) :=
  (List.range pre.1.validators.data.size).foldlM (fun pre i => do
    let index ← liftAccessor (liftArith (Uint64.ofNatChecked i))
    let reward := deltas.rewards.getD i 0
    let penalty := deltas.penalties.getD i 0
    let pre ← recordBalance .rewards (fun _ => pure (reward.toNat, 0))
      (fun s => liftAccessor (increaseBalance s index reward)) pre
    recordBalance penaltySource (fun _ => pure (0, penalty.toNat))
      (fun s => liftAccessor (decreaseBalance s index penalty)) pre) pre

def replayRewards {fork : Fork} (pre : BalanceReplay preset fork) :
    Except TransitionError (BalanceReplay preset fork) := do
  if getCurrentEpoch pre.1 = GENESIS_EPOCH then return pre
  let ordinary ← rewardPasses config pre.1
  let inactivity ← getInactivityPenaltyDeltas config pre.1
  if .altair ≤ fork then
    let pre ← ordinary.foldlM (fun pre deltas => replayDeltas .penalties deltas pre) pre
    replayDeltas .inactivity inactivity pre
  else
    -- Phase 0 combines arrays first; splitting their saturating debits has the same endpoint.
    let rewards ← (List.range pre.1.validators.data.size).mapM fun i =>
      liftAccessor (liftArith (Uint64.ofNatChecked
        ((ordinary.map fun deltas => (deltas.rewards.getD i 0).toNat).sum)))
    -- Each pass has one explicit zero per validator on the side it leaves alone.
    let zeros := Array.replicate pre.1.validators.data.size (0 : Gwei)
    let pre ← replayDeltas .penalties { rewards := rewards.toArray, penalties := zeros } pre
    let pre ← ordinary.foldlM (fun pre deltas =>
      replayDeltas .penalties { rewards := zeros, penalties := deltas.penalties } pre) pre
    replayDeltas .inactivity { rewards := zeros, penalties := inactivity.penalties } pre

/-- One stage of the epoch replay, over the stages that run before the payments. -/
def epochReplayAction {fork : Fork} (stage : EpochStage) (pre : BalanceReplay preset fork) :
    Except TransitionError (BalanceReplay preset fork) :=
  match stage with
  -- Justification and inactivity change no balance and record nothing.
  | .justification => carryBalance (processJustificationAndFinalization config) pre
  | .inactivity =>
    if altair : .altair ≤ fork then carryBalance (processInactivityUpdates config · altair) pre
    else pure pre
  -- The rewards record their protocol-computed limit.
  | .rewards => replayRewards (config := config) pre
  -- Registry updates change no balance and record nothing.
  | .registry => carryBalance (processRegistryUpdates config) pre
  -- The slashings record their protocol-computed limit.
  | .slashings =>
    recordBalance .slashings (fun s => return (0, ← delayedSlashingLimit s)) processSlashings pre
  -- The eth1 reset changes no balance and records nothing.
  | .eth1Reset =>
    if before : fork < .hegota then carryBalance (processEth1DataReset before) pre else pure pre
  -- Pending deposits and pending consolidations record their consumed amounts.
  | .pendingDeposits =>
    if electra : .pectra ≤ fork then do
      let deposited ← processPendingDeposits config checks pre.1 electra
      return (deposited, pre.2 ++ [{ source := .deposits
                                     before := ⟨fork, pre.1⟩
                                     after := ⟨fork, deposited⟩
                                     creditLimit := consumedDeposits pre.1 deposited electra
                                     debitLimit := 0 }])
    else pure pre
  | .pendingConsolidations =>
    if electra : .pectra ≤ fork then do
      let consolidated ← processPendingConsolidations pre.1 electra
      let moved := consumedConsolidations pre.1 consolidated electra
      return (consolidated, pre.2 ++
        [{ source := .consolidations
           before := ⟨fork, pre.1⟩
           after := ⟨fork, consolidated⟩
           creditLimit := moved
           debitLimit := moved }])
    else pure pre
  -- A stage that is absent at the fork, or that runs after the payments, leaves the pair unchanged.
  | _ => pure pre

/-- The replay ends after the last balance-changing epoch pass, before effective-balance updates.

It runs the stages before the payments, in the order of the stage schedule. -/
@[no_expose] def epochBalanceReplay {fork : Fork} (s : BeaconState preset fork) :
    Except TransitionError (BalanceReplay preset fork) :=
  EpochTrace.run (epochReplayAction (config := config) (checks := checks))
    EpochStage.prefixStages (s, [])

/-- The whistleblower and penalty limits of a slashing of some indices, read at its input state.

Every index must name a validator.

Only the validators slashable at the current epoch count, since a slashing skips the others. -/
def slashingLimits {fork : Fork} (indices : List ValidatorIndex) (s : BeaconState preset fork) :
    Except TransitionError (Nat × Nat) := do
  let validators ← liftAccessor (indices.mapM (getValidator s))
  let slashable := validators.filter fun v => isSlashableValidator v (getCurrentEpoch s)
  let p := EthLib.Consensus.parameters preset fork
  return ((slashable.map fun v => v.effectiveBalance.toNat /
      p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat).sum,
    (slashable.map fun v => v.effectiveBalance.toNat / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat).sum)

/-- The credit and debit limits of a sync aggregate, read at its input state.

Each seat credits its member's reward and the proposer's share, or debits the member's reward.
-/
def syncAggregateLimits {fork : Fork} (s : BeaconState preset fork) :
    Except TransitionError (Nat × Nat) := do
  let reward ← syncParticipantReward s
  let proposer ← syncProposerReward reward
  return (preset.SYNC_COMMITTEE_SIZE.toNat * (reward.toNat + proposer.toNat),
    preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat)

/-- Pre-Gloas block replay, with limits read at the actual site of each operation. -/
def blockBalanceReplay {fork : Fork} (early : fork < .glamsterdam)
    (engine : ExecutionEngine preset fork) (s : BeaconState preset fork)
    (block : BeaconBlock preset fork) : Except TransitionError (BalanceReplay preset fork) := do
  let before := Nat.lt_trans early (by decide : Fork.glamsterdam < .hegota)
  let pre ← carryBalance (processBlockHeader · block) (s, [])
  let pre ← if bellatrix : .bellatrix ≤ fork then
      recordBalance .withdrawals (fun s => do
        if capella : .shapella ≤ fork then
          return (0, ((← getExpectedWithdrawals s capella).withdrawals.toList.map
            fun w => w.amount.toNat).sum)
        else return (0, 0))
        (processBlockExecution config checks engine · block.body bellatrix) pre
    else pure pre
  let pre ← carryBalance (processRandao config checks · block.body) pre
  let pre ← carryBalance (processEth1Data before · block.body) pre
  let expected ← expectedDepositCount pre.1 before
  let deposits := (block.body.deposits before).data
  ensure (deposits.size = expected) (.wrongDepositCount deposits.size expected)
  let pre ← block.body.proposerSlashings.data.toList.foldlM (fun pre sl =>
    recordBalance .slashings (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre) pre
  let pre ← block.body.attesterSlashings.data.toList.foldlM (fun pre sl =>
    recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre) pre
  let pre ← block.body.attestations.data.toList.foldlM (fun pre att =>
    recordBalance .rewards (fun site => do
      return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
      (processAttestation config checks · s.latestBlockHeader.slot att) pre) pre
  let pre ← (block.body.deposits before).data.toList.foldlM (fun pre dep =>
    recordBalance .deposits (fun _ => pure (if fork < .pectra then dep.data.amount.toNat else 0, 0))
      (processDeposit config checks before · dep) pre) pre
  let pre ← carryBalance (fun s => block.body.exits.foldlM
    (processVoluntaryExit config checks) s) pre
  let pre ← carryBalance (processBlsToExecutionChanges config checks · block.body) pre
  let pre ← if electra : .pectra ≤ fork then do
      let requests := block.body.executionRequests ⟨electra, early⟩
      let pre ← carryBalance (fun s => requests.deposits.data.foldlM
        (processDepositRequest · electra ·) s) pre
      let pre ← carryBalance (fun s => requests.withdrawals.data.foldlM
        (processWithdrawalRequest config · electra ·) s) pre
      requests.consolidations.data.toList.foldlM (fun pre request =>
        recordBalance .excess (fun s => pure (0,
          match findValidatorByPubkey s request.sourcePubkey with
          | none => 0
          | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
          (processConsolidationRequest config · electra request) pre) pre
    else pure pre
  -- From Altair the sync aggregate comes last, as in the block, which runs it before PQ only.
  if altair : .altair ≤ fork ∧ fork < .pq then
    recordBalance .sync syncAggregateLimits
      (processSyncAggregate config checks · altair (block.body.syncAggregate altair)) pre
  else pure pre

/-- From Gloas: the replay of the payload of the parent, with one event per consolidation request.
-/
def parentBalanceReplay {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) (pre : BalanceReplay preset fork) :
    Except TransitionError (BalanceReplay preset fork) := do
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  let parented ← processParentExecutionPayload config checks pre.1 gloas body
  let requests := body.parentExecutionRequests gloas
  let parentBid := pre.1.latestExecutionPayloadBid gloas
  let parentSlot := pre.1.latestBlockHeader.slot
  -- An empty parent leaves the state as it is.
  if (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ parentBid.blockHash then
    return (parented, pre.2)
  -- The builder payment, the deposit and withdrawal requests: no record.
  let pre ← carryBalance (fun s => do
    let s ← settleParentPayment s gloas
    let s ← requests.deposits.data.toList.foldlM (processDepositRequest · electra ·) s
    requests.withdrawals.data.toList.foldlM (processWithdrawalRequest config · electra ·) s) pre
  -- Each consolidation request records the balance above the floor of its source.
  let pre ← requests.consolidations.data.toList.foldlM (fun pre request =>
    recordBalance .excess (fun s => pure (0,
      match findValidatorByPubkey s request.sourcePubkey with
      | none => 0
      | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
      (processConsolidationRequest config · electra request) pre) pre
  -- Builder requests, PQ registrations, voluntary exits and the record: no balance.
  carryBalance (fun s => do
    let s ← (requests.builderDeposits gloas).data.toList.foldlM
      (processBuilderDepositRequest config checks · gloas ·) s
    let s ← (requests.builderExits gloas).data.toList.foldlM
      (processBuilderExitRequest config · gloas ·) s
    let s ← processParentPqRegistrations s requests
    let s ← processParentVoluntaryExits config s requests
    let bits ← liftAccessor
      (writeCircular (s.executionPayloadAvailability gloas).bits parentSlot true)
    return { s with
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => parentBid.blockHash }) pre

/-- From Gloas: the limits of the withdrawals of a block, read at their input state.

They debit at most the expected withdrawals of validators, and only after a full parent.

A withdrawal to a builder debits the registry of builders, not the balances.
-/
def gloasWithdrawalLimits {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (s : BeaconState preset fork) : Except TransitionError (Nat × Nat) := do
  if isParentBlockFull s gloas then
    let expected ← getExpectedWithdrawals s (Nat.le_trans (by decide) gloas)
    return (0, ((expected.withdrawals.toList.filter fun w => !isBuilderIndex w.validatorIndex).map
      fun w => w.amount.toNat).sum)
  else return (0, 0)

/-- Block replay from Gloas, with limits read at the input of each recorded stage.

The payload of the parent runs first, with one event for each of its consolidation requests.

The withdrawals and the bid form one stage, whose withdrawals run only after a full parent.

The vote on the deposit contract runs only before Heze.

The operations follow the Gloas list.

Before PQ the sync aggregate follows; from PQ nothing does.
-/
def gloasBlockBalanceReplay {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (engine : ExecutionEngine preset fork) (s : BeaconState preset fork)
    (block : BeaconBlock preset fork) : Except TransitionError (BalanceReplay preset fork) := do
  -- The payload of the parent records one event for each of its consolidation requests.
  let pre ← parentBalanceReplay (config := config) (checks := checks) gloas block.body (s, [])
  let pre ← carryBalance (processBlockHeader · block) pre
  -- The withdrawals debit at most the expected withdrawals of validators, after a full parent.
  let pre ← recordBalance .withdrawals (gloasWithdrawalLimits gloas)
      (processBlockExecution config checks engine · block.body (Nat.le_trans (by decide) gloas))
      pre
  let pre ← carryBalance (processRandao config checks · block.body) pre
  -- The vote on the deposit contract runs only before Heze, which drops it.
  let pre ← (if early : fork < .hegota then carryBalance (processEth1Data early · block.body) pre
    else pure pre)
  let pre ← block.body.proposerSlashings.data.toList.foldlM (fun pre sl =>
    recordBalance .slashings (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre) pre
  let pre ← block.body.attesterSlashings.data.toList.foldlM (fun pre sl =>
    recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre) pre
  let pre ← block.body.attestations.data.toList.foldlM (fun pre att =>
    recordBalance .rewards (fun site => do
      return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
      (processAttestation config checks · s.latestBlockHeader.slot att) pre) pre
  let pre ← carryBalance (fun s => block.body.exits.foldlM
    (processVoluntaryExit config checks) s) pre
  let pre ← carryBalance (processBlsToExecutionChanges config checks · block.body) pre
  let pre ← carryBalance (fun s => block.body.payloadVotes.foldlM
    (processPayloadAttestation config checks · gloas ·) s) pre
  -- Before PQ the block holds its sync aggregate.
  --
  -- From PQ nothing follows the operations.
  if beforePq : fork < .pq then
    have altair : .altair ≤ fork ∧ fork < .pq := ⟨Nat.le_trans (by decide) gloas, beforePq⟩
    recordBalance .sync syncAggregateLimits
      (processSyncAggregate config checks · altair (block.body.syncAggregate altair)) pre
  else pure pre

private theorem replay_fold_result {α : Type} {fork : Fork}
    -- A pass over one item, and a replay of it that also records events.
    (action : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork))
    (replay : BalanceReplay preset fork → α → Except TransitionError (BalanceReplay preset fork))
    -- From any events, the replay of an item ends where its successful pass ends.
    (step : ∀ s x t, action s x = .ok t → ∀ events,
      ∃ recorded, replay (s, events) x = .ok (t, recorded))
    -- The items, and the states before and after them.
    (items : List α) (s t : BeaconState preset fork)
    -- The pass over all the items succeeds from `s` with `t`.
    (ok : items.foldlM action s = .ok t)
    -- The events recorded before the items.
    (events : List (BalanceEvent preset)) :
    -- The replay of all the items succeeds from `s` with `t` and some recorded events.
    ∃ recorded, items.foldlM replay (s, events) = .ok (t, recorded) := by
  induction items generalizing s events with
  | nil =>
    cases ok
    exact ⟨events, rfl⟩
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok ⊢
    obtain ⟨middle, first, rest⟩ := ok
    obtain ⟨recorded, replayed⟩ := step s x middle first events
    obtain ⟨final, replayedRest⟩ := ih middle rest recorded
    exact ⟨final, (middle, recorded), replayed, replayedRest⟩

private theorem replayDeltas_result {fork : Fork} (s t : BeaconState preset fork)
    (source : BalanceSource) (deltas : RewardsAndPenalties)
    (ok : applyAllDeltas s deltas = .ok t) (events : List (BalanceEvent preset)) :
    ∃ recorded, replayDeltas source deltas (s, events) = .ok (t, recorded) := by
  unfold replayDeltas applyAllDeltas at *
  apply replay_fold_result _ _ ?_ _ s t ok events
  intro state i after step previous
  simp only [applyDeltas, bind_ok_iff, liftAccessor_ok, exists_rewardEntry (0 : Gwei)] at step
  obtain ⟨index, indexOk, _, raised, raisedOk, _, loweredOk⟩ := step
  have indexLift := liftAccessor_ok.mpr indexOk
  have raisedLift := liftAccessor_ok.mpr raisedOk
  have loweredLift := liftAccessor_ok.mpr loweredOk
  simp only [recordBalance, indexLift, raisedLift, loweredLift,
    bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

private theorem replayRewards_altair {fork : Fork} (altair : .altair ≤ fork)
    (s t : BeaconState preset fork) (events : List (BalanceEvent preset))
    (ok : processRewardsAndPenalties config s = .ok t) :
    ∃ recorded, replayRewards (config := config) (s, events) = .ok (t, recorded) := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · simp only [processRewardsAndPenalties, genesis, ↓reduceIte, pure,
      Except.pure, Except.ok.injEq] at ok
    subst t
    exact ⟨events, by simp only [replayRewards, genesis, ↓reduceIte]; rfl⟩
  · simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte,
      bind_ok_iff, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
      bind_pure] at ok
    obtain ⟨ordinary, ordinaryOk, inactivity, inactivityOk, middle, ordinaryApplied,
      inactivityApplied⟩ := ok
    obtain ⟨recorded, ordinaryReplay⟩ := replay_fold_result applyAllDeltas
      (fun pre deltas => replayDeltas .penalties deltas pre)
      (fun s deltas t ok events => replayDeltas_result s t .penalties deltas ok events)
      ordinary s middle ordinaryApplied events
    obtain ⟨final, inactivityReplay⟩ :=
      replayDeltas_result middle t .inactivity inactivity inactivityApplied recorded
    refine ⟨final, ?_⟩
    simp only [replayRewards, rewardPasses, genesis, altair, ↓reduceIte, ↓reduceDIte,
      ordinaryOk, inactivityOk, ordinaryReplay, inactivityReplay,
      bind, Except.bind]

private theorem replay_distinct_exists {α σ ε : Type} {step : σ → α → Except ε σ}
    (key : α → Nat) (Ready : σ → α → Prop)
    (advance : ∀ last x, Ready last x → ∃ next, step last x = .ok next ∧
      ∀ y, key y ≠ key x → Ready last y → Ready next y) :
    ∀ (xs : List α) (start : σ), (xs.map key).Nodup → (∀ x ∈ xs, Ready start x) →
      ∃ out, xs.foldlM step start = .ok out
  | [], start, _, _ => ⟨start, rfl⟩
  | x :: rest, start, distinct, ready => by
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨next, stepped, keeps⟩ := advance start x (ready x List.mem_cons_self)
    obtain ⟨out, folded⟩ := replay_distinct_exists key Ready advance rest next distinct.2
      fun y member => keeps y (fun same => distinct.1 (same ▸ List.mem_map_of_mem member))
        (ready y (List.mem_cons_of_mem _ member))
    exact ⟨out, by rw [List.foldlM_cons, stepped]; exact folded⟩

private theorem replay_apply_exists {fork : Fork} (s : BeaconState preset fork)
    (rewards penalties : Array Gwei)
    (lengths : rewards.size = s.validators.data.size ∧ penalties.size = s.validators.data.size)
    (ready : ∀ i, i < s.validators.data.size → i < 2 ^ 64 ∧
      ∃ balance, s.balances.data[i]? = some balance ∧
        balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64) :
    ∃ t, applyAllDeltas s { rewards, penalties } = .ok t := by
  unfold applyAllDeltas
  refine replay_distinct_exists id (fun (last : BeaconState preset fork) i =>
      ∃ inside : i < last.balances.data.size, i < 2 ^ 64 ∧ i < rewards.size ∧
        i < penalties.size ∧ last.balances.data[i].toNat + (rewards.getD i 0).toNat < 2 ^ 64)
    (fun last i ⟨inside, lt, reward, penalty, fit⟩ => ?_) _ s (by simpa using List.nodup_range) ?_
  · intro i member
    obtain ⟨small, balance, found, fits⟩ := ready i (List.mem_range.mp member)
    obtain ⟨inside, same⟩ := Array.getElem?_eq_some_iff.mp found
    have bound := List.mem_range.mp member
    exact ⟨inside, small, by rwa [lengths.1], by rwa [lengths.2], by simpa [same] using fits⟩
  · refine ⟨_, applyDeltas_eq_ok_iff.mpr ⟨lt, reward, penalty, inside, fit, rfl⟩,
      fun j other ⟨insideJ, ltJ, rj, pj, fitJ⟩ => ?_⟩
    have ne : i ≠ j := fun same => other same.symm
    exact ⟨by simpa [BeaconState.putBalance] using insideJ, ltJ, rj, pj,
      by simpa [BeaconState.putBalance, Array.getElem_set, ne] using fitJ⟩

private theorem replay_indices_small {fork : Fork} {s t : BeaconState preset fork}
    {deltas : RewardsAndPenalties} (ok : applyAllDeltas s deltas = .ok t)
    {i : Nat} (inside : i < s.validators.data.size) : i < 2 ^ 64 := by
  have all := foldlM_forall_of_ok (P := fun j => j < 2 ^ 64)
    (fun _ _ _ step => (applyDeltas_eq_ok_iff.mp step).1) _ _ _ ok
  exact all i (List.mem_range.mpr inside)

private theorem replay_penalties_exists {fork : Fork} (s : BeaconState preset fork)
    (penalties : List (Array Gwei)) (n : Nat) (sized : n = s.validators.data.size)
    (lengths : ∀ p ∈ penalties, p.size = n)
    (ready : ∀ i, i < s.validators.data.size → i < 2 ^ 64 ∧
      ∃ balance, s.balances.data[i]? = some balance) :
    ∃ t, (penalties.map fun penalty => ({ rewards := Array.replicate n 0, penalties := penalty } :
      RewardsAndPenalties)).foldlM applyAllDeltas s = .ok t := by
  induction penalties generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons p ps ih =>
    obtain ⟨middle, applied⟩ := replay_apply_exists s (Array.replicate n 0) p
        ⟨by simp [sized], (lengths _ List.mem_cons_self).trans sized⟩ (fun i inside => by
      obtain ⟨small, balance, found⟩ := ready i inside
      exact ⟨small, balance, found, by
        rw [replicate_getD_zero, UInt64.toNat_zero, Nat.add_zero]
        exact balance.toNat_lt_size⟩)
    have sizes := sameSizes_applyAllDeltas applied
    obtain ⟨t, rest⟩ := ih middle (sized.trans sizes.1.symm)
        (fun p mem => lengths p (List.mem_cons_of_mem _ mem)) (fun i inside => by
      rw [sizes.1] at inside
      obtain ⟨balance, _, _, found⟩ := (applyAllDeltas_balances applied i).1 inside
      exact ⟨(ready i inside).1, _, found⟩)
    exact ⟨t, by simpa only [List.map_cons, List.foldlM_cons, applied, bind, Except.bind]
      using rest⟩

/-- The instrumented reward pass has the same endpoint as the real reward pass. -/
private theorem replayRewards_result {fork : Fork} (s t : BeaconState preset fork)
    (events : List (BalanceEvent preset))
    (ok : processRewardsAndPenalties config s = .ok t) :
    ∃ recorded, replayRewards (config := config) (s, events) = .ok (t, recorded) := by
  by_cases altair : .altair ≤ fork
  · exact replayRewards_altair altair s t events ok
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · simp only [processRewardsAndPenalties, genesis, ↓reduceIte, pure,
      Except.pure, Except.ok.injEq] at ok
    subst t
    exact ⟨events, by simp only [replayRewards, genesis, ↓reduceIte]; rfl⟩
  simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at ok
  obtain ⟨⟨rewards, penalties⟩, computed, applied⟩ := ok
  obtain ⟨source, target, head, inclusion, inactivity, sourceOk, targetOk, headOk,
    inclusionOk, inactivityOk, sums⟩ := getAttestationDeltas_getD _ computed
  let ordinary := [source, target, head, inclusion]
  let amounts := (List.range s.validators.data.size).map fun i => rewards.getD i 0
  have amountsOk : (List.range s.validators.data.size).mapM (fun i =>
      liftAccessor (liftArith (Uint64.ofNatChecked
        ((ordinary.map fun deltas => (deltas.rewards.getD i 0).toNat).sum)))) = .ok amounts := by
    apply mapM_eq_ok_iff.mpr
    refine ⟨by simp [amounts], fun i inside => ?_⟩
    simp only [List.length_range] at inside
    have sum := (sums i inside).1
    have value : ((ordinary.map fun deltas => (deltas.rewards.getD i 0).toNat).sum) =
        (rewards.getD i 0).toNat := by simpa [ordinary, Nat.add_assoc] using sum.symm
    simp only [amounts, List.getElem_map, List.getElem_range, value]
    rw [Uint64.ofNatChecked_ok_iff.mpr ⟨(rewards.getD i 0).toNat_lt_size, rfl⟩]
    rfl
  have amountAt (i : Nat) (inside : i < s.validators.data.size) :
      amounts.toArray.getD i 0 = rewards.getD i 0 := by
    simp [amounts, Array.getD, inside]
  let zeros := Array.replicate s.validators.data.size (0 : Gwei)
  obtain ⟨raised, raisedOk⟩ := replay_apply_exists s amounts.toArray zeros
      (by simp [amounts, zeros]) (fun i inside => by
    obtain ⟨balance, found, fits, _⟩ := (applyAllDeltas_balances applied i).1 inside
    exact ⟨replay_indices_small applied inside, balance, found, by rwa [amountAt i inside]⟩)
  let ps := [source.penalties, target.penalties, head.penalties, inclusion.penalties,
      inactivity.penalties]
  have length (p : Array Gwei) (mem : p ∈ ps) : p.size = s.validators.data.size := by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact (getAttestationComponentDeltas_size (bind_ok_iff.mp sourceOk).choose_spec.2).2
    · exact (getAttestationComponentDeltas_size (bind_ok_iff.mp targetOk).choose_spec.2).2
    · exact (getAttestationComponentDeltas_size (bind_ok_iff.mp headOk).choose_spec.2).2
    · exact (getInclusionDelayDeltas_size inclusionOk).2
    · exact (getInactivityPenaltyDeltas_size inactivityOk).2
  obtain ⟨final, loweredOk⟩ := replay_penalties_exists raised ps _
      (sameSizes_applyAllDeltas raisedOk).1.symm length (fun i inside => by
    have original : i < s.validators.data.size :=
      (sameSizes_applyAllDeltas raisedOk).1 ▸ inside
    obtain ⟨balance, _, _, found⟩ := (applyAllDeltas_balances raisedOk i).1 original
    exact ⟨replay_indices_small applied original, _, found⟩)
  have inclusionZero (i : Nat) : inclusion.penalties.getD i 0 = 0 := by
    unfold getInclusionDelayDeltas at inclusionOk
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at inclusionOk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := inclusionOk
    exact replicate_getD_zero _ _
  have endpoint : final = t := by
    have finalFrame : final = {s with balances := final.balances} := by
      have kept := foldlM_ok_invariant
        (fun next : BeaconState preset fork => next = {s with balances := next.balances})
        (fun _ _ _ previous step => by rw [applyAllDeltas_frame step, previous])
        (applyAllDeltas_frame raisedOk) loweredOk
      exact kept
    have balances : final.balances = t.balances := by
      suffices data : final.balances.data = t.balances.data by
        have ext (a b : Balances preset fork) (h : a.data = b.data) : a = b := by
          cases a
          cases b
          cases h
          rfl
        exact ext _ _ data
      apply Array.ext_getElem?
      intro i
      by_cases inside : i < s.validators.data.size
      · obtain ⟨balance, found, fits, result⟩ := (applyAllDeltas_balances applied i).1 inside
        obtain ⟨balance', found', fits', result'⟩ :=
          (applyAllDeltas_balances raisedOk i).1 inside
        have same : balance' = balance := Option.some.inj (found'.symm.trans found)
        subst balance'
        have lowered := (foldlM_applyAllDeltas_balances loweredOk i).1
          (by rwa [(sameSizes_applyAllDeltas raisedOk).1])
        rw [lowered, result', result]
        simp only [Option.map_some, Option.some.injEq]
        apply UInt64.toNat_inj.mp
        have empty := replicate_getD_zero s.validators.data.size i
        simp only [ps, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
          zeros, empty, UInt64.add_zero, Uint64.toNat_saturatingSub, UInt64.toNat_zero,
          Nat.sub_zero, amountAt i inside, inclusionZero]
        rw [← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.sub_add_eq]
        rw [(sums i inside).2]
        simp only [Nat.add_assoc]
      · rw [(applyAllDeltas_balances applied i).2 (by omega)]
        rw [(foldlM_applyAllDeltas_balances loweredOk i).2.2
          (by rw [(sameSizes_applyAllDeltas raisedOk).1]; omega)]
        exact (applyAllDeltas_balances raisedOk i).2 (by omega)
    rw [finalFrame, applyAllDeltas_frame applied, balances]
  subst final
  have folded : (({ rewards := amounts.toArray, penalties := zeros } : RewardsAndPenalties) ::
      ps.map fun penalties => { rewards := zeros, penalties }).foldlM applyAllDeltas s =
      .ok t := by
    simpa only [List.foldlM_cons, raisedOk, bind, Except.bind] using loweredOk
  -- The final inactivity pass has the same state action, but a different event label.
  simp only [ps, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil,
    bind_pure, bind_ok_iff] at folded
  obtain ⟨r, rOk, a, aOk, b, bOk, c, cOk, d, dOk, lastOk⟩ := folded
  obtain ⟨er, erOk⟩ := replayDeltas_result s r .penalties _ rOk events
  obtain ⟨ea, eaOk⟩ := replayDeltas_result r a .penalties _ aOk er
  obtain ⟨eb, ebOk⟩ := replayDeltas_result a b .penalties _ bOk ea
  obtain ⟨ec, ecOk⟩ := replayDeltas_result b c .penalties _ cOk eb
  obtain ⟨ed, edOk⟩ := replayDeltas_result c d .penalties _ dOk ec
  obtain ⟨et, etOk⟩ := replayDeltas_result d t .inactivity _ lastOk ed
  refine ⟨et, ?_⟩
  simp only [replayRewards, rewardPasses, genesis, altair, ↓reduceIte, ↓reduceDIte,
    sourceOk, targetOk, headOk, inclusionOk, inactivityOk, bind, Except.bind, pure, Except.pure]
  change (do
    let rs ← (List.range s.validators.data.size).mapM (fun i =>
      liftAccessor (liftArith (Uint64.ofNatChecked
        ((ordinary.map fun (deltas : RewardsAndPenalties) =>
            (deltas.rewards.getD i 0).toNat).sum))))
    let pre ← replayDeltas .penalties { rewards := rs.toArray, penalties := zeros } (s, events)
    let pre ← ordinary.foldlM (fun pre (deltas : RewardsAndPenalties) =>
      replayDeltas .penalties { rewards := zeros, penalties := deltas.penalties } pre) pre
    replayDeltas .inactivity { rewards := zeros, penalties := inactivity.penalties } pre) =
      .ok (t, et)
  simp only [amountsOk, erOk, ordinary, List.foldlM_cons, List.foldlM_nil,
    eaOk, ebOk, ecOk, edOk, etOk, bind, Except.bind, pure, Except.pure]

private theorem carryBalance_result {fork : Fork} {s t : BeaconState preset fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    (ok : action s = .ok t) (events : List (BalanceEvent preset)) :
    carryBalance action (s, events) = .ok (t, events) := by
  simp [carryBalance, ok]

private theorem recordBalance_result {fork : Fork} {s t : BeaconState preset fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    (ok : action s = .ok t) (bounded : ∃ limit, limits s = .ok limit)
    (source : BalanceSource) (events : List (BalanceEvent preset)) :
    ∃ recorded, recordBalance source limits action (s, events) = .ok (t, recorded) := by
  obtain ⟨⟨credit, debit⟩, computed⟩ := bounded
  refine ⟨events ++ [⟨source, ⟨fork, s⟩, ⟨fork, t⟩, credit, debit⟩], ?_⟩
  simp only [recordBalance, computed, ok, bind, Except.bind, pure, Except.pure]

/-- A fold of recorded stages ends at the state of the fold of their actions. -/
private theorem record_fold_state {α : Type} {fork : Fork} (source : BalanceSource)
    (limits : α → BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork))
    (items : List α) (pre post : BalanceReplay preset fork)
    (ok : items.foldlM (fun pre x => recordBalance source (limits x) (action · x) pre) pre =
      .ok post) :
    items.foldlM action pre.1 = .ok post.1 := by
  induction items generalizing pre with
  | nil =>
    cases ok
    rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok ⊢
    obtain ⟨middle, first, rest⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨_, -, after, acted, rfl⟩ := first
    exact ⟨after, acted, ih _ rest⟩

/-- From Gloas, the replay of a parent payload ends at the state after the real step. -/
theorem parentBalanceReplay_parent {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {pre post : BalanceReplay preset fork}
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    processParentExecutionPayload config checks pre.1 gloas body = .ok post.1 := by
  unfold parentBalanceReplay at ok
  obtain ⟨parented, parentedOk, ok⟩ := bind_ok_iff.mp ok
  rw [parentedOk]
  dsimp only at ok
  split at ok
  · cases ok
    rfl
  -- A full parent: the stages are the pieces of the real step.
  rename_i full
  obtain ⟨empty, -, -⟩ | ⟨-, settled, deposited, withdrawn, consolidated, builderDeposited, exited,
    validatorRegistrations, builderRegistrations, requested,
    bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk,
    registrationsOk, requestedOk, bitsOk, rfl⟩ :=
    processParentExecutionPayload_ok parentedOk
  · exact absurd empty full
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  simp only [carryBalance, settledOk, depositsOk, withdrawalsOk, bind, Except.bind, pure,
    Except.pure, Except.ok.injEq] at carriedOk
  subst carriedOk
  have folded := record_fold_state _ _ _ _ _ _ recordedOk
  rw [consolidationsOk, Except.ok.injEq] at folded
  simp only [carryBalance, ← folded, buildersOk, exitsOk, registrationsOk,
    requestedOk, liftAccessor, bitsOk, Except.mapError, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at last
  subst last
  rfl

/-- From Gloas, a parent payload that the step accepts has a replay from any recorded events. -/
theorem parentBalanceReplay_result {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {s t : BeaconState preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t)
    (prior : List (BalanceEvent preset)) :
    ∃ events, parentBalanceReplay (config := config) (checks := checks) gloas body (s, prior) =
      .ok (t, events) := by
  obtain ⟨empty, -, rfl⟩ | ⟨full, settled, deposited, withdrawn, consolidated, builderDeposited,
    exited, validatorRegistrations, builderRegistrations,
    requested, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk,
    registrationsOk, requestedOk, bitsOk, tEq⟩ := processParentExecutionPayload_ok ok
  · refine ⟨prior, ?_⟩
    simp only [parentBalanceReplay, ok, bind, Except.bind, empty, ne_eq, not_false_eq_true,
      ↓reduceIte, pure, Except.pure]
  -- A full parent: each consolidation request records a limit that is always computed.
  obtain ⟨recorded, recordedOk⟩ := replay_fold_result
    (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·)
    (fun pre request => recordBalance .excess (fun s => pure (0,
      match findValidatorByPubkey s request.sourcePubkey with
      | none => 0
      | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) request) pre)
    (fun _ _ _ step events => recordBalance_result step ⟨_, rfl⟩ _ events)
    _ withdrawn consolidated consolidationsOk prior
  refine ⟨recorded, ?_⟩
  simp only [pure, Except.pure] at recordedOk
  simp only [parentBalanceReplay, ok, full, ne_eq, not_true_eq_false, ↓reduceIte, carryBalance,
    settledOk, depositsOk, withdrawalsOk, recordedOk, buildersOk, exitsOk,
    registrationsOk, requestedOk, liftAccessor, bitsOk, Except.mapError, tEq, bind, Except.bind,
    pure, Except.pure]

/-- From Gloas, the replay of a parent payload adds only events of the excess source. -/
theorem parentBalanceReplay_sources {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {pre post : BalanceReplay preset fork}
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    ∀ event ∈ post.2, event ∈ pre.2 ∨ event.source = .excess := by
  unfold parentBalanceReplay at ok
  obtain ⟨parented, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · cases ok
    exact fun event member => .inl member
  -- The carries keep the events, and each request records one event of the excess source.
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at carriedOk last
  obtain ⟨middle, -, rfl⟩ := carriedOk
  obtain ⟨_, -, rfl⟩ := last
  refine foldlM_ok_invariant (b := (middle, pre.2)) (b' := recorded)
    (fun p : BalanceReplay preset fork => ∀ event ∈ p.2, event ∈ pre.2 ∨ event.source = .excess)
    (fun _ request _ h step => ?_) (fun event member => .inl member) recordedOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, -, _, -, rfl⟩ := step
  intro event member
  rcases List.mem_append.mp member with old | added
  · exact h event old
  · simp only [List.mem_singleton] at added
    exact .inr (by rw [added])

/-- A pass recorded under another source adds no consolidation event. -/
private theorem record_no_consolidations {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (other : source ≠ .consolidations)
    (initial : ∀ e ∈ pre.2, e.source ≠ .consolidations)
    (ok : recordBalance source limits action pre = .ok post) :
    ∀ e ∈ post.2, e.source ≠ .consolidations := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  intro e member
  rcases List.mem_append.mp member with old | new
  · exact initial e old
  · obtain rfl := List.mem_singleton.mp new
    exact other

/-- A carried pass adds no event. -/
private theorem carry_no_consolidations {fork : Fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : ∀ e ∈ pre.2, e.source ≠ .consolidations)
    (ok : carryBalance action pre = .ok post) : ∀ e ∈ post.2, e.source ≠ .consolidations := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, rfl⟩ := ok
  exact initial

/-- Before Gloas, the replay of a block records no consolidation event. -/
theorem blockBalanceReplay_no_consolidations {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : ∀ e ∈ post.2, e.source ≠ .consolidations := by
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp ok
  have headedNone := carry_no_consolidations (fun _ member => by cases member) headedOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at rest
    obtain ⟨executed, executedOk, rest⟩ := bind_ok_iff.mp rest
    have executedNone := record_no_consolidations (by decide) headedNone executedOk
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at rest
    have executedNone := headedNone
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoNone := carry_no_consolidations executedNone randaoOk
    have votedNone := carry_no_consolidations randaoNone votedOk
    have proposedNone := foldlM_ok_invariant (fun p => ∀ e ∈ p.2, e.source ≠ .consolidations)
      (fun _ _ _ h ok => record_no_consolidations (by decide) h ok) votedNone proposedOk
    have attestedNone := foldlM_ok_invariant (fun p => ∀ e ∈ p.2, e.source ≠ .consolidations)
      (fun _ _ _ h ok => record_no_consolidations (by decide) h ok) proposedNone attestedOk
    have rewardedNone := foldlM_ok_invariant (fun p => ∀ e ∈ p.2, e.source ≠ .consolidations)
      (fun _ _ _ h ok => record_no_consolidations (by decide) h ok) attestedNone rewardedOk
    have depositedNone := foldlM_ok_invariant (fun p => ∀ e ∈ p.2, e.source ≠ .consolidations)
      (fun _ _ _ h ok => record_no_consolidations (by decide) h ok) rewardedNone depositOk
    have exitedNone := carry_no_consolidations depositedNone exitOk
    have changedNone := carry_no_consolidations exitedNone changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have depositsNone := carry_no_consolidations changedNone depositRequestOk
      have withdrawalsNone := carry_no_consolidations depositsNone withdrawalOk
      have requestedNone := foldlM_ok_invariant
        (fun p => ∀ e ∈ p.2, e.source ≠ .consolidations)
        (fun _ _ _ h ok => record_no_consolidations (by decide) h ok) withdrawalsNone
        consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedNone := changedNone
    all_goals
      split at rest
      · exact record_no_consolidations (by decide) requestedNone rest
      · cases rest; exact requestedNone

/-- From Gloas, the replay of a block records no consolidation event.

The payload of the parent records only events of the excess source. -/
theorem gloasBlockBalanceReplay_no_consolidations {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : ∀ e ∈ post.2, e.source ≠ .consolidations := by
  unfold gloasBlockBalanceReplay at ok
  obtain ⟨paid, paidOk, rest⟩ := bind_ok_iff.mp ok
  have paidNone : ∀ e ∈ paid.2, e.source ≠ .consolidations := fun e member source => by
    rcases parentBalanceReplay_sources paidOk e member with old | excess
    · cases old
    · rw [excess] at source
      cases source
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp rest
  have headedNone := carry_no_consolidations paidNone headedOk
  obtain ⟨withdrawn, withdrawnOk, rest⟩ := bind_ok_iff.mp rest
  have withdrawnNone := record_no_consolidations (by decide) headedNone withdrawnOk
  obtain ⟨revealed, revealedOk, rest⟩ := bind_ok_iff.mp rest
  have revealedNone := carry_no_consolidations withdrawnNone revealedOk
  obtain ⟨voted, votedOk, rest⟩ := bind_ok_iff.mp rest
  -- The vote on the deposit contract, before Heze, records nothing.
  have votedNone : ∀ e ∈ voted.2, e.source ≠ .consolidations := by
    split at votedOk
    · exact carry_no_consolidations revealedNone votedOk
    · cases votedOk
      exact revealedNone
  obtain ⟨proposed, proposedOk, rest⟩ := bind_ok_iff.mp rest
  have proposedNone := foldlM_ok_invariant (fun p => ∀ e ∈ p.2, e.source ≠ .consolidations)
    (fun _ _ _ h ok => record_no_consolidations (by decide) h ok) votedNone proposedOk
  obtain ⟨attested, attestedOk, rest⟩ := bind_ok_iff.mp rest
  have attestedNone := foldlM_ok_invariant (fun p => ∀ e ∈ p.2, e.source ≠ .consolidations)
    (fun _ _ _ h ok => record_no_consolidations (by decide) h ok) proposedNone attestedOk
  obtain ⟨rewarded, rewardedOk, rest⟩ := bind_ok_iff.mp rest
  have rewardedNone := foldlM_ok_invariant (fun p => ∀ e ∈ p.2, e.source ≠ .consolidations)
    (fun _ _ _ h ok => record_no_consolidations (by decide) h ok) attestedNone rewardedOk
  obtain ⟨exited, exitedOk, rest⟩ := bind_ok_iff.mp rest
  have exitedNone := carry_no_consolidations rewardedNone exitedOk
  obtain ⟨changed, changedOk, rest⟩ := bind_ok_iff.mp rest
  have changedNone := carry_no_consolidations exitedNone changedOk
  obtain ⟨present, presentOk, rest⟩ := bind_ok_iff.mp rest
  have presentNone := carry_no_consolidations changedNone presentOk
  -- From PQ there is no sync aggregate, so the replay ends there.
  split at rest
  · exact record_no_consolidations (by decide) presentNone rest
  · simp only [pure, Except.pure, Except.ok.injEq] at rest
    subst rest
    exact presentNone

private theorem delayedSlashingLimit_result {fork : Fork} {s t : BeaconState preset fork}
    (ok : processSlashings s = .ok t) : ∃ limit, delayedSlashingLimit s = .ok limit := by
  simp only [processSlashings, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨total, totalOk, sum, sumOk, scaled, scaledOk, _⟩ := ok
  simp only [delayedSlashingLimit, bind_ok_iff, liftAccessor_ok, totalOk, sumOk,
    Except.ok.injEq, pure, Except.pure]
  exact ⟨_, total, rfl, sum, rfl, rfl⟩

/-- The six stages of an epoch before the pending deposits, with two values that they compute.

These are the events of the replay of the rewards, and the limit of the slashings. -/
structure ReplayedPrefix (config : Config) (checks : SignatureChecks) {fork : Fork}
    (s reset : BeaconState preset fork) extends EpochPrefix config checks s reset where
  /-- The events of the replay of the rewards. -/
  recorded : List (BalanceEvent preset)
  /-- The limit of the slashings. -/
  limit : Nat
  replay : replayRewards (config := config) (scored, []) = .ok (rewarded, recorded)
  limitOk : delayedSlashingLimit registered = .ok limit

/-- The six stages of an epoch before the pending deposits replay their rewards and slashings. -/
theorem _root_.EthLib.Consensus.EpochPrefix.replayed {fork : Fork}
    {s reset : BeaconState preset fork} (epoch : EpochPrefix config checks s reset) :
    Nonempty (ReplayedPrefix config checks s reset) :=
  have ⟨recorded, replay⟩ := replayRewards_result _ _ [] epoch.rewardedOk
  have ⟨limit, limitOk⟩ := delayedSlashingLimit_result epoch.slashedOk
  ⟨{ epoch with recorded, limit, replay, limitOk }⟩

/-- A successful replay is a trace of the replay over the stages before the payments. -/
theorem epochBalanceReplay_trace {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    EpochTrace (epochReplayAction (config := config) (checks := checks))
      EpochStage.prefixStages (s, []) post :=
  EpochTrace.run_ok_iff.mp ok
/-- Justification, inactivity, registry updates and the eth1 reset record nothing. -/
private theorem epochReplayAction_carried {fork : Fork} {k : EpochStage}
    (member : k ∈ [EpochStage.justification, .inactivity, .registry, .eth1Reset])
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks k s t)
    (events : List (BalanceEvent preset)) :
    epochReplayAction (config := config) (checks := checks) k (s, events) = .ok (t, events) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp only [EpochStage.Edge] at edge <;>
    simp only [epochReplayAction]
  case inl | inr.inr.inl => exact carryBalance_result edge events
  all_goals
    split at edge <;> rename_i h <;> simp only [h, ↓reduceDIte]
    · exact carryBalance_result edge events
    · subst edge
      rfl

/-- Each stage before the payments has a replay step that reaches the same state. -/
private theorem epochReplayAction_of_action {fork : Fork} {k : EpochStage}
    (member : k ∈ EpochStage.prefixStages) {s t : BeaconState preset fork}
    (ok : EpochStage.action config checks k s = .ok t) (events : List (BalanceEvent preset)) :
    ∃ recorded, epochReplayAction (config := config) (checks := checks) k (s, events) =
      .ok (t, recorded) := by
  have edge := EpochStage.action_cases.mp ok
  cases k
  case justification | inactivity | registry | eth1Reset =>
    exact ⟨events, epochReplayAction_carried (by simp) edge events⟩
  all_goals simp only [EpochStage.Edge] at edge
  all_goals simp only [epochReplayAction]
  case rewards => exact replayRewards_result s t events edge
  case slashings =>
    obtain ⟨limit, computed⟩ := delayedSlashingLimit_result edge
    exact recordBalance_result edge ⟨(0, limit), by rw [computed]; rfl⟩ .slashings events
  case pendingDeposits | pendingConsolidations =>
    split at edge <;> rename_i h <;> simp only [h, ↓reduceDIte]
    · simp only [edge, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
    · subst edge
      exact ⟨events, rfl⟩
  all_goals simp [EpochStage.prefixStages] at member

/-- A trace of stages before the payments has a replay trace with the same end state. -/
private theorem epochReplay_of_trace {fork : Fork} {ks : List EpochStage}
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) ks s t)
    (inside : ∀ k ∈ ks, k ∈ EpochStage.prefixStages) (events : List (BalanceEvent preset)) :
    ∃ recorded, EpochTrace (epochReplayAction (config := config) (checks := checks)) ks
      (s, events) (t, recorded) := by
  induction trace generalizing events with
  | nil => exact ⟨events, .nil⟩
  | cons first rest ih =>
    obtain ⟨middle, step⟩ := epochReplayAction_of_action (inside _ List.mem_cons_self) first events
    obtain ⟨recorded, tail⟩ := ih (fun k member => inside k (List.mem_cons_of_mem _ member)) middle
    exact ⟨recorded, .cons step tail⟩

/-- The stages before the payments have a replay with the same end state. -/
theorem epochBalanceReplay_before {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t) :
    ∃ events, epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events) := by
  rw [epochBeforePayments_eq_run] at ok
  obtain ⟨events, trace⟩ := epochReplay_of_trace (EpochTrace.run_ok_iff.mp ok)
    (fun _ member => member) []
  exact ⟨events, EpochTrace.run_ok_iff.mpr trace⟩

/-- The remaining epoch passes keep balances; the replay endpoint is the effective-update input.

The epoch is cut after the stages before the payments, which have a replay.

The payments and the stages up to the update keep the registry and the balances.

The stages after the effective-balance update keep the validators and the balances. -/
theorem epochBalanceReplay_result_before {fork : Fork} (s t : BeaconState preset fork)
    (ok : processEpoch config checks s = .ok t) :
    ∃ middle updated events,
      epochBalanceReplay (config := config) (checks := checks) s = .ok (middle, events) ∧
      processEffectiveBalanceUpdates middle = .ok updated ∧
      updated.validators = t.validators ∧ middle.balances = t.balances ∧
      epochBeforePayments config checks s = .ok middle := by
  obtain ⟨middle, paid, head, paidOk, tail⟩ := processEpoch_cut .payments ok
  rw [stagesBefore_payments] at head
  obtain ⟨events, replay⟩ := epochReplay_of_trace head (fun _ member => member) []
  obtain ⟨ready, updated, between, updatedOk, rest⟩ :=
    tail.cut_after (last := .effectiveBalances) (by decide)
  have paidEdge := EpochStage.action_cases.mp paidOk
  have betweenSame := sameBalancesRegistryScores_between between
  have validators : ready.validators = middle.validators :=
    betweenSame.2.1.trans (paidEdge.validators_eq ⟨nofun, nofun, nofun⟩)
  have balances : ready.balances = middle.balances :=
    betweenSame.1.trans (paidEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩)
  have updatedEdge := EpochStage.action_cases.mp updatedOk
  change processEffectiveBalanceUpdates ready = .ok updated at updatedEdge
  -- The update reads only the registry and the balances, so it runs alike from the replay end.
  have resultOk := processEffectiveBalanceUpdates_congr validators.symm balances.symm updatedEdge
  have kept := balanceDrift_late rest
  exact ⟨middle, _, events, EpochTrace.run_ok_iff.mpr replay, resultOk, kept.1.symm,
    (balances.symm.trans (processEffectiveBalanceUpdates_balances updatedEdge).symm).trans
      kept.2.symm,
    (epochBeforePayments_eq_run config checks s).trans (EpochTrace.run_ok_iff.mpr head)⟩

/-- The replay endpoint supplies the effective-update input and keeps the final balances. -/
theorem epochBalanceReplay_result {fork : Fork} (s t : BeaconState preset fork)
    (ok : processEpoch config checks s = .ok t) :
    ∃ middle updated events,
      epochBalanceReplay (config := config) (checks := checks) s = .ok (middle, events) ∧
      processEffectiveBalanceUpdates middle = .ok updated ∧
      updated.validators = t.validators ∧ middle.balances = t.balances := by
  obtain ⟨middle, updated, events, replay, update, validators, balances, _⟩ :=
    epochBalanceReplay_result_before s t ok
  exact ⟨middle, updated, events, replay, update, validators, balances⟩

private theorem slashingLimits_result {fork : Fork} (s : BeaconState preset fork)
    (indices : List ValidatorIndex)
    (found : ∀ i ∈ indices, ∃ v, getValidator s i = .ok v) :
    ∃ limit, slashingLimits indices s = .ok limit := by
  obtain ⟨validators, computed⟩ := mapM_exists_ok found
  simp only [slashingLimits, bind_ok_iff, liftAccessor_ok]
  exact ⟨_, validators, computed, rfl⟩

private theorem proposerLimits_result {fork : Fork} {s t : BeaconState preset fork}
    {sl : ProposerSlashing _} (ok : processProposerSlashing config checks s sl = .ok t) :
    ∃ limit, slashingLimits [sl.signedHeader1.message.proposerIndex] s = .ok limit := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  apply slashingLimits_result
  intro i member
  simp only [List.mem_singleton] at member
  exact member ▸ ⟨run.proposer, run.proposerOk⟩

private theorem attesterLimits_result {fork : Fork} {s t : BeaconState preset fork}
    {sl : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s sl = .ok t) :
    ∃ limit, slashingLimits (slashingIndices sl) s = .ok limit := by
  obtain ⟨_, first, _⟩ := processAttesterSlashing_checks ok
  apply slashingLimits_result
  intro i member
  rw [slashingIndices, mem_sortedSet, List.mem_filter, decide_eq_true_iff] at member
  exact isValidIndexedAttestation_getValidator first i (by simpa using member.1)

private theorem attestationCredit_result {fork : Fork} {s t : BeaconState preset fork}
    {att : Attestation preset fork} {parent : Slot}
    (ok : processAttestation config checks s parent att = .ok t) :
    ∃ credit, attestationCredit config s att parent = .ok credit := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, -⟩ := processAttestationAltair_steps ok
    simp only [attestationCredit, altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok]
    exact ⟨_, run.earned, run.earnedOk, run.total, run.totalOk, run.attesters, run.attestersOk,
      (run.updated, run.numerator), run.foldedOk, rfl⟩
  · simp only [attestationCredit, altair, ↓reduceDIte]
    exact ⟨0, rfl⟩

private theorem syncAggregateLimits_result {fork : Fork} {s t : BeaconState preset fork}
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    ∃ limit, syncAggregateLimits s = .ok limit := by
  obtain ⟨run, -⟩ := processSyncAggregate_ok ok
  simp only [syncAggregateLimits, run.rewardOk, run.proposerRewardOk, bind, Except.bind, pure,
    Except.pure]
  exact ⟨_, rfl⟩

private theorem execution_bounds {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The execution engine and the block body.
    (engine : ExecutionEngine preset fork)
    (body : BeaconBlockBody preset fork)
    -- The fork is Bellatrix or later.
    (bellatrix : .bellatrix ≤ fork)
    -- The execution pass of the block succeeds from `s` with `t`.
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    -- The limit at `s` has no credit and a debit: the expected withdrawals from Capella, else 0.
    ∃ debit, (if capella : .shapella ≤ fork then do
        return (0, ((← getExpectedWithdrawals s capella).withdrawals.toList.map
          fun w => w.amount.toNat).sum)
      else pure (0, 0)) = Except.ok (0, debit) ∧
      -- The pass raises no balance.
      balanceCredits s t ≤ 0 ∧
      -- The pass lowers the balances by at most `debit` in total.
      balanceDebits s t ≤ debit := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
  -- The fields written after the withdrawals keep the balances.
  have credits : balanceCredits s run.result = balanceCredits s run.withdrawn := rfl
  have debits : balanceDebits s run.result = balanceDebits s run.withdrawn := rfl
  rw [credits, debits]
  by_cases capella : .shapella ≤ fork
  · obtain ⟨expected, expectedOk, _, applied⟩ :=
      processWithdrawals_expected early (run.withdrawnOk capella)
    obtain ⟨v, applied, balances, _⟩ := applyExpectedWithdrawals_balances applied
    have bounds := withdrawal_debit_bound s v expected.withdrawals applied
    -- Before Gloas no withdrawal goes to a builder.
    have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simp only [notGloas, decide_false, Bool.false_and, Bool.not_false,
      List.filter_true] at bounds
    refine ⟨(expected.withdrawals.toList.map fun w => w.amount.toNat).sum, ?_, ?_, ?_⟩
    · simp [capella, expectedOk, bind, Except.bind, pure, Except.pure]
    · simpa only [balanceCredits, actualBalanceAt, balances] using bounds.1.le
    · simpa only [balanceDebits, actualBalanceAt, balances] using bounds.2
  · refine ⟨0, by simp [capella, pure, Except.pure], ?_⟩
    -- Before Capella no withdrawals run.
    rw [run.withdrawnBefore (Nat.lt_of_not_le capella)]
    simp [balanceCredits, balanceDebits]

private theorem gloasWithdrawalLimits_result {fork : Fork} {s t : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ∃ limit, gloasWithdrawalLimits gloas s = .ok limit := by
  unfold gloasWithdrawalLimits
  simp only [processBlockExecution, gloas, ↓reduceDIte, bind_ok_iff] at ok
  obtain ⟨withdrawn, withdrawnOk, -⟩ := ok
  simp only [processWithdrawals, gloas, ↓reduceDIte] at withdrawnOk
  by_cases full : isParentBlockFull s gloas = true
  · simp only [full, ↓reduceIte, bind_ok_iff] at withdrawnOk
    obtain ⟨expected, expectedOk, -⟩ := withdrawnOk
    simp only [full, ↓reduceIte, expectedOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  · simp only [full, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- Every real pre-Gloas block has the exact endpoint of the instrumented passes. -/
theorem blockBalanceReplay_result {fork : Fork} (s t : BeaconState preset fork)
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork)
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ events, blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok (t, events) := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have beforePq : fork < .pq := Nat.lt_trans early (by decide)
  obtain ⟨run, processed⟩ := processBlock_ok ok
  have operationsOk := run.operatedOk
  -- Before Gloas no parent payload runs, so the header runs on the state before the block.
  have headerOk := run.input.headedOk
  rw [run.input.parentedBefore early] at headerOk
  have randaoOk := run.input.revealedOk
  have eth1Ok := run.input.votedOk before
  have executedReplay : ∃ events,
      (if bellatrix : Fork.bellatrix ≤ fork then
        recordBalance .withdrawals (fun site => do
          if capella : Fork.shapella ≤ fork then
            return (0, ((← getExpectedWithdrawals site capella).withdrawals.toList.map
              fun w => w.amount.toNat).sum)
          else return (0, 0))
          (processBlockExecution config checks engine · block.body bellatrix) (run.input.headed, [])
        else pure (run.input.headed, [])) =
      (Except.ok (run.input.executed, events) : Except TransitionError _) := by
    by_cases h : Fork.bellatrix ≤ fork
    · simp only [h, ↓reduceDIte]
      have executionOk := run.input.executedOk h
      obtain ⟨_, limits, _⟩ := execution_bounds early engine block.body h executionOk
      exact recordBalance_result executionOk ⟨_, limits⟩ _ []
    · have executionOk := run.input.executedBefore (Nat.lt_of_not_le h)
      exact ⟨[], by simp only [h, ↓reduceDIte, executionOk]; rfl⟩
  obtain ⟨executionEvents, executionReplay⟩ := executedReplay
  simp only [processOperations, gloas, ↓reduceDIte, bind_ok_iff,
    ← Array.foldlM_toList] at operationsOk
  obtain ⟨expected, expectedOk, _, countOk, proposed, proposedOk, attestedSlashes,
    attestedSlashesOk, attested, attestedOk, deposited, depositedOk,
    exited, exitedOk, changed, changedOk, requestsOk⟩ := operationsOk
  obtain ⟨proposedEvents, proposedReplay⟩ := replay_fold_result
    (processProposerSlashing config checks)
    (fun pre sl => recordBalance .slashings
      (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre)
    (fun _ _ _ step events => recordBalance_result step (proposerLimits_result step) _ events)
    _ run.input.result proposed proposedOk executionEvents
  obtain ⟨slashedEvents, slashedReplay⟩ := replay_fold_result
    (processAttesterSlashing config checks)
    (fun pre sl => recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre)
    (fun _ _ _ step events => recordBalance_result step (attesterLimits_result step) _ events)
    _ proposed attestedSlashes attestedSlashesOk proposedEvents
  obtain ⟨attestedEvents, attestedReplay⟩ := replay_fold_result
    (processAttestation config checks · s.latestBlockHeader.slot ·)
    (fun pre att => recordBalance .rewards (fun site => do
      return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
      (processAttestation config checks · s.latestBlockHeader.slot att) pre)
    (fun site att result step events => recordBalance_result step (by
      obtain ⟨credit, computed⟩ := attestationCredit_result step
      exact ⟨(credit, 0), by rw [computed]; rfl⟩) _ events)
    _ attestedSlashes attested attestedOk slashedEvents
  obtain ⟨depositEvents, depositReplay⟩ := replay_fold_result
    (processDeposit config checks before)
    (fun pre dep => recordBalance .deposits
      (fun _ => pure (if fork < .pectra then dep.data.amount.toNat else 0, 0))
      (processDeposit config checks before · dep) pre)
    (fun _ _ _ step events => recordBalance_result step ⟨_, rfl⟩ _ events)
    _ attested deposited depositedOk attestedEvents
  have requestReplay : ∃ events, (if electra : Fork.pectra ≤ fork then do
      let requests := block.body.executionRequests ⟨electra, early⟩
      let pre ← carryBalance (fun site => requests.deposits.data.foldlM
        (processDepositRequest · electra ·) site) (changed, depositEvents)
      let pre ← carryBalance (fun site => requests.withdrawals.data.foldlM
        (processWithdrawalRequest config · electra ·) site) pre
      requests.consolidations.data.toList.foldlM (fun pre request =>
        recordBalance .excess (fun site => pure (0,
          match findValidatorByPubkey site request.sourcePubkey with
          | none => 0
          | some i => actualBalanceAt ⟨fork, site⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
          (processConsolidationRequest config · electra request) pre) pre
      else pure (changed, depositEvents)) =
        (Except.ok (run.operated, events) : Except TransitionError _) := by
    split at requestsOk <;> rename_i h
    · simp only [processExecutionRequests, bind_ok_iff] at requestsOk
      obtain ⟨deposits, depositsOk, withdrawals, withdrawalsOk, consolidationsOk⟩ := requestsOk
      obtain ⟨events, replay⟩ := replay_fold_result
        (processConsolidationRequest config · h ·)
        (fun pre request => recordBalance .excess (fun site => pure (0,
          match findValidatorByPubkey site request.sourcePubkey with
          | none => 0
          | some i => actualBalanceAt ⟨fork, site⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
          (processConsolidationRequest config · h request) pre)
        (fun _ _ _ step events => recordBalance_result step ⟨_, rfl⟩ _ events)
        _ withdrawals run.operated (by simpa only [← Array.foldlM_toList] using consolidationsOk)
        depositEvents
      refine ⟨events, ?_⟩
      have depositsReplay := carryBalance_result (action := fun site =>
        (block.body.executionRequests ⟨h, early⟩).deposits.data.foldlM
          (processDepositRequest · h ·) site) depositsOk depositEvents
      have withdrawalsReplay := carryBalance_result (action := fun site =>
        (block.body.executionRequests ⟨h, early⟩).withdrawals.data.foldlM
          (processWithdrawalRequest config · h ·) site) withdrawalsOk depositEvents
      simp only [h, ↓reduceDIte, depositsReplay, withdrawalsReplay, replay, bind, Except.bind]
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact ⟨depositEvents, by simp only [h, ↓reduceDIte, requestsOk]; rfl⟩
  obtain ⟨requestEvents, requestsReplay⟩ := requestReplay
  have syncedReplay : ∃ events, (if altair : Fork.altair ≤ fork ∧ fork < .pq then
      recordBalance .sync syncAggregateLimits
        (processSyncAggregate config checks · altair (block.body.syncAggregate altair))
        (run.operated, requestEvents)
      else pure (run.operated, requestEvents)) =
        (Except.ok (t, events) : Except TransitionError _) := by
    rw [processed]
    by_cases h : Fork.altair ≤ fork ∧ fork < .pq
    · rw [dite_eq_left h]
      exact recordBalance_result (run.syncedOk h) (syncAggregateLimits_result (run.syncedOk h))
        _ _
    -- Before Altair no sync aggregate runs, so the block ends with the operations.
    · rw [run.result_of_lt_altair (Nat.lt_of_not_le fun altair => h ⟨altair, beforePq⟩),
        dite_eq_right h]
      exact ⟨requestEvents, rfl⟩
  obtain ⟨events, synced⟩ := syncedReplay
  have headerReplay := carryBalance_result (action := (processBlockHeader · block)) headerOk []
  have randaoReplay := carryBalance_result
    (action := (processRandao config checks · block.body)) randaoOk executionEvents
  have eth1Replay := carryBalance_result (action := (processEth1Data before · block.body))
    eth1Ok executionEvents
  have exitReplay := carryBalance_result
    (action := fun site => block.body.exits.foldlM
      (processVoluntaryExit config checks) site)
    (by simpa only [← Array.foldlM_toList] using exitedOk) depositEvents
  have changeReplay := carryBalance_result
    (action := (processBlsToExecutionChanges config checks · block.body)) changedOk depositEvents
  refine ⟨events, ?_⟩
  by_cases altair : Fork.altair ≤ fork <;> by_cases bellatrix : Fork.bellatrix ≤ fork <;>
    by_cases electra : Fork.pectra ≤ fork
  all_goals
    simp only [altair, bellatrix, electra, beforePq, true_and, false_and, ↓reduceDIte, bind,
      Except.bind, pure,
      Except.pure] at executionReplay requestsReplay synced attestedReplay depositReplay
    simp only [blockBalanceReplay, altair, bellatrix, electra, beforePq, true_and, false_and,
      ↓reduceDIte,
      headerReplay, executionReplay, randaoReplay, eth1Replay,
      expectedOk, countOk, proposedReplay, slashedReplay, attestedReplay, depositReplay,
      exitReplay, changeReplay, requestsReplay, synced,
      bind, Except.bind, pure, Except.pure]
    repeat' (split at requestsReplay <;> simp_all)

def upgradeBalanceReplay (s : ForkedBeaconState preset) :
    Except TransitionError (List (BalanceEvent preset)) := do
  if upgradeDue config s then
    let next ← upgradeNext config checks s
    let rest ← upgradeBalanceReplay next.val
    if s.fork = .dencun then
      if electra : .pectra ≤ next.val.fork then
        let queued := ((next.val.state.pendingDeposits electra).data.toList.map
          fun d => d.amount.toNat).sum
        return { source := .crossing
                 before := s
                 after := next.val
                 creditLimit := 0
                 debitLimit := queued } :: rest
      else return rest
    else return rest
  else return []
termination_by Fork.last.ctorIdx + 1 - s.fork.ctorIdx
decreasing_by
  have later : s.fork.ctorIdx < next.val.fork.ctorIdx := next.property
  have bounded : next.val.fork.ctorIdx ≤ Fork.last.ctorIdx := by cases next.val.fork <;> decide
  omega

def _root_.EthLib.Consensus.Step.balanceEvents {x y : ForkedBeaconState preset}
    (step : Step config checks x y) :
    Except TransitionError (List (BalanceEvent preset)) :=
  match step with
  | .block engine signed _ _ => do
    if early : x.fork < .glamsterdam then
      return (← blockBalanceReplay (config := config) (checks := checks)
        early engine x.state signed.message).2
    else
      return (← gloasBlockBalanceReplay (config := config) (checks := checks)
        (Nat.le_of_not_lt early) engine x.state signed.message).2
  | .slot _ => do
    let cached ← processSlot x.state
    let next ← liftAccessor (liftArith (Uint64.addChecked x.state.slot 1))
    let events ← if next % preset.SLOTS_PER_EPOCH = 0 then do
        pure (← epochBalanceReplay (config := config) (checks := checks) cached).2
      else pure []
    let advanced ← advanceSlot config checks x.state
    return events ++
      (← upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩)

/-- Before Gloas, the events of a block step are those of the replay of its block. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_block {fork : Fork}
    -- The states before and after the block, the execution engine and the signed block.
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The signed block applies to `s` with its result checked, and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    {events : List (BalanceEvent preset)}
    -- The block step records the events `events`.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    -- The replay of the block records the same events and ends at the state after the block.
    blockBalanceReplay (config := config) (checks := checks) early engine s signed.message =
      .ok (t, events) := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨blockEvents, blockReplay⟩ :=
    blockBalanceReplay_result _ _ early engine signed.message run.processedOk
  simp only [Step.balanceEvents, early, ↓reduceDIte, blockReplay,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq] at replayed
  subst replayed
  exact blockReplay

/-- From Gloas, a block that the transition accepts replays to the state after it.

From PQ the proof of the block changes no state, and no sync aggregate follows. -/
theorem gloasBlockBalanceReplay_result {fork : Fork} (s t : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork)
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ events, gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok (t, events) := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨run, processed⟩ := processBlock_ok ok
  have operationsOk := run.operatedOk
  -- From Gloas, each step before the operations runs, except the vote from Heze.
  have paidOk := run.input.parentedOk gloas
  have headerOk := run.input.headedOk
  have executionOk := run.input.executedOk bellatrix
  have randaoOk := run.input.revealedOk
  -- Before PQ the sync aggregate runs last, and from PQ nothing follows the operations.
  have syncOk : (if altair : .altair ≤ fork ∧ fork < .pq then
      processSyncAggregate config checks run.operated altair (block.body.syncAggregate altair)
    else pure run.operated) = .ok t := by
    rw [processed]
    split
    · exact run.syncedOk ‹_›
    · rw [show run.result = run.operated from run.syncedBefore ‹_›]
      rfl
  simp only [processOperations, gloas, ↓reduceDIte, processOperationsGloas,
    bind_ok_iff, ← Array.foldlM_toList] at operationsOk
  -- The steps of the operations; from PQ the proof check between them changes no state.
  obtain ⟨proposed, proposedOk, attestedSlashes, attestedSlashesOk, attested, attestedOk, exited,
      exitedOk, changed, changedOk, last, payloadOk, rest⟩ : ∃ proposed,
      block.body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
        run.input.result = .ok proposed ∧ ∃ attestedSlashes,
      block.body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposed = .ok attestedSlashes ∧ ∃ attested,
      block.body.attestations.data.toList.foldlM
        (processAttestation config checks · s.latestBlockHeader.slot ·) attestedSlashes =
          .ok attested ∧ ∃ exited,
      block.body.exits.toList.foldlM (processVoluntaryExit config checks) attested =
        .ok exited ∧ ∃ changed,
      processBlsToExecutionChanges config checks exited block.body = .ok changed ∧ ∃ last,
      block.body.payloadVotes.toList.foldlM (processPayloadAttestation config checks · gloas ·)
        changed = .ok last ∧
      (if altair : .altair ≤ fork ∧ fork < .pq then
          processSyncAggregate config checks last altair (block.body.syncAggregate altair)
        else pure last) = .ok t := by
    by_cases pq : .pq ≤ fork
    · simp only [pq, ↓reduceDIte, bind_ok_iff] at operationsOk
      obtain ⟨proposed, proposedOk, attestedSlashes,
        attestedSlashesOk, attested, attestedOk, _, -, exited, exitedOk, changed, changedOk,
        payloadOk⟩ := operationsOk
      exact ⟨proposed, proposedOk, attestedSlashes, attestedSlashesOk, attested, attestedOk,
        exited, exitedOk, changed, changedOk, _, payloadOk, syncOk⟩
    · simp only [pq, ↓reduceDIte, bind_ok_iff] at operationsOk
      obtain ⟨proposed, proposedOk, attestedSlashes,
        attestedSlashesOk, attested, attestedOk, exited, exitedOk, changed, changedOk,
        payloadOk⟩ := operationsOk
      exact ⟨proposed, proposedOk, attestedSlashes, attestedSlashesOk, attested, attestedOk,
        exited, exitedOk, changed, changedOk, _, payloadOk, syncOk⟩
  -- The payload of the parent records a limit for each consolidation request it carries.
  obtain ⟨paidEvents, paidReplay⟩ := parentBalanceReplay_result (config := config)
    (checks := checks) paidOk []
  have headerReplay := carryBalance_result (action := (processBlockHeader · block)) headerOk
    paidEvents
  -- The withdrawals read the expected withdrawals only after a full parent.
  obtain ⟨executionEvents, executionReplay⟩ :=
    recordBalance_result (limits := gloasWithdrawalLimits gloas)
    (action := (processBlockExecution config checks engine · block.body bellatrix))
    executionOk (gloasWithdrawalLimits_result gloas executionOk) .withdrawals paidEvents
  have randaoReplay := carryBalance_result
    (action := (processRandao config checks · block.body)) randaoOk executionEvents
  -- The vote runs only before Heze.
  --
  -- From Heze the state after the RANDAO reveal carries over.
  have eth1Replay : (if early : fork < .hegota then
      carryBalance (processEth1Data early · block.body) (run.input.revealed, executionEvents)
      else pure (run.input.revealed, executionEvents)) =
        (Except.ok (run.input.result, executionEvents) : Except TransitionError _) := by
    split
    · exact carryBalance_result (run.input.votedOk _) executionEvents
    · rename_i heze
      rw [show run.input.result = run.input.revealed from
        run.input.votedSkipped (Nat.le_of_not_lt heze)]
      rfl
  obtain ⟨proposedEvents, proposedReplay⟩ := replay_fold_result
    (processProposerSlashing config checks)
    (fun pre sl => recordBalance .slashings
      (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre)
    (fun _ _ _ step events => recordBalance_result step (proposerLimits_result step) _ events)
    _ run.input.result proposed proposedOk executionEvents
  obtain ⟨slashedEvents, slashedReplay⟩ := replay_fold_result
    (processAttesterSlashing config checks)
    (fun pre sl => recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre)
    (fun _ _ _ step events => recordBalance_result step (attesterLimits_result step) _ events)
    _ proposed attestedSlashes attestedSlashesOk proposedEvents
  obtain ⟨attestedEvents, attestedReplay⟩ := replay_fold_result
    (processAttestation config checks · s.latestBlockHeader.slot ·)
    (fun pre att => recordBalance .rewards (fun site => do
      return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
      (processAttestation config checks · s.latestBlockHeader.slot att) pre)
    (fun site att result step events => recordBalance_result step (by
      obtain ⟨credit, computed⟩ := attestationCredit_result step
      exact ⟨(credit, 0), by rw [computed]; rfl⟩) _ events)
    _ attestedSlashes attested attestedOk slashedEvents
  have exitReplay := carryBalance_result
    (action := fun site => block.body.exits.foldlM
      (processVoluntaryExit config checks) site)
    (by simpa only [← Array.foldlM_toList] using exitedOk) attestedEvents
  -- The changes of credentials are one fold over the block.
  have changeReplay := carryBalance_result
    (action := (processBlsToExecutionChanges config checks · block.body))
    changedOk attestedEvents
  have payloadReplay := carryBalance_result
    (action := fun site => block.body.payloadVotes.foldlM
      (processPayloadAttestation config checks · gloas ·) site)
    (by simpa only [← Array.foldlM_toList] using payloadOk) attestedEvents
  simp only [bind, Except.bind] at executionReplay attestedReplay
  by_cases beforePq : fork < .pq
  · -- Before PQ the block holds its sync aggregate.
    have altair : .altair ≤ fork ∧ fork < .pq := ⟨Nat.le_trans (by decide) gloas, beforePq⟩
    rw [dite_eq_left altair] at rest
    obtain ⟨events, synced⟩ := recordBalance_result
      (action := (processSyncAggregate config checks · altair (block.body.syncAggregate altair)))
      rest (syncAggregateLimits_result rest)
      .sync attestedEvents
    refine ⟨events, ?_⟩
    simp only [gloasBlockBalanceReplay, paidReplay, headerReplay, executionReplay, randaoReplay,
      eth1Replay, proposedReplay, slashedReplay, attestedReplay, exitReplay, changeReplay,
      payloadReplay, beforePq, ↓reduceDIte, synced, bind, Except.bind]
  · -- From PQ nothing follows the operations.
    rw [dite_eq_right fun altair => beforePq altair.2] at rest
    cases rest
    refine ⟨attestedEvents, ?_⟩
    simp only [gloasBlockBalanceReplay, paidReplay, headerReplay, executionReplay, randaoReplay,
      eth1Replay, proposedReplay, slashedReplay, attestedReplay, exitReplay, changeReplay,
      payloadReplay, beforePq, ↓reduceDIte, bind, Except.bind]
    rfl

/-- From Gloas, the events of a block step are those of the Gloas replay. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_block_gloas {fork : Fork}
    -- The states before and after the block, the execution engine and the signed block.
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The signed block applies to `s` with its result checked, and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {events : List (BalanceEvent preset)}
    -- The block step records the events `events`.
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    -- The Gloas replay of the block records the same events and ends at the state after the block.
    gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine s
      signed.message = .ok (t, events) := by
  have notEarly : ¬ fork < .glamsterdam := Nat.not_lt_of_le gloas
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨blockEvents, blockReplay⟩ := gloasBlockBalanceReplay_result _ _ gloas engine
    signed.message run.processedOk
  simp only [Step.balanceEvents, notEarly, ↓reduceDIte, blockReplay,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq] at replayed
  subst replayed
  exact blockReplay

/-- At every fork, a block step records no consolidation event. -/
theorem _root_.EthLib.Consensus.Step.block_balanceEvents_no_consolidations {fork : Fork}
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    ∀ e ∈ events, e.source ≠ .consolidations := by
  by_cases early : fork < .glamsterdam
  · exact blockBalanceReplay_no_consolidations early engine signed.message
      (Step.balanceEvents_block early replayed)
  · exact gloasBlockBalanceReplay_no_consolidations (Nat.le_of_not_lt early) engine
      signed.message (Step.balanceEvents_block_gloas (Nat.le_of_not_lt early) replayed)

/-- An epoch-boundary slot records its epoch passes and the subsequent fork-upgrade passes. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_epoch_slot
    -- The states before and after the slot step.
    {x y : ForkedBeaconState preset}
    -- The slot step, fork upgrades included, succeeds from `x` with `y`.
    (ok : advanceSlotAcross config checks x = .ok y)
    -- The intermediate states, the next slot and two lists of events.
    {cached middle advanced : BeaconState preset x.fork} {next : Slot}
    {events crossings : List (BalanceEvent preset)}
    -- The caching of the slot of `x` gives `cached`.
    (cachedOk : processSlot x.state = .ok cached)
    -- The slot after that of `x` does not overflow, and it is `next`.
    (nextOk : liftAccessor (liftArith (Uint64.addChecked x.state.slot 1)) =
      (Except.ok next : Except TransitionError Slot))
    -- The slot `next` is the first of an epoch.
    (last : next % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch replay from `cached` ends at `middle` and records `events`.
    (replayed : epochBalanceReplay (config := config) (checks := checks) cached =
      .ok (middle, events))
    -- The advance of `x` by one slot, epoch passes included, gives `advanced`.
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    -- The replay of the fork upgrades from `advanced` records `crossings`.
    (crossed : upgradeBalanceReplay (config := config) (checks := checks)
      ⟨x.fork, advanced⟩ = .ok crossings) :
    -- The slot step records the epoch events, then the upgrade events.
    (Step.slot ok).balanceEvents = .ok (events ++ crossings) := by
  simp [Step.balanceEvents, cachedOk, nextOk, last, replayed, advancedOk, crossed,
    pure, Except.pure, bind, Except.bind]

/-- The balance events of the run, for each step that starts at an epoch of at most `high + 1`. -/
def _root_.EthLib.Consensus.Run.balanceEvents {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y →
      Except TransitionError (List (BalanceEvent preset))
  | _, .nil => pure []
  | _, .snoc (middle := m) pre step => do
    let prior ← pre.balanceEvents high
    if (getCurrentEpoch m.state).toNat ≤ high + 1 then
      return prior ++ (← step.balanceEvents)
    else return prior

/-- Filtering by the same horizon preserves the selected prefix's events. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_prefix {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (tail : Run config checks m y) (high : Nat)
    (events : List (BalanceEvent preset))
    (ok : (pre.append tail).balanceEvents high = .ok events) :
    ∃ before, pre.balanceEvents high = .ok before ∧ before <+: events := by
  induction tail generalizing events with
  | nil => exact ⟨events, ok, List.prefix_refl _⟩
  | snoc tail step ih =>
    simp only [Run.append, Run.balanceEvents, bind_ok_iff] at ok
    obtain ⟨prior, priorOk, remaining⟩ := ok
    obtain ⟨before, beforeOk, initial⟩ := ih prior priorOk
    refine ⟨before, beforeOk, ?_⟩
    split at remaining
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at remaining
      obtain ⟨added, _, rfl⟩ := remaining
      exact initial.trans (List.prefix_append _ _)
    · cases remaining
      exact initial

/-- Each step of a run that ends before PQ ends before PQ. -/
theorem _root_.EthLib.Consensus.Run.Contains.fork_lt_pq
    {x y u v : ForkedBeaconState preset} {run : Run config checks x y}
    {step : Step config checks u v} (member : run.Contains step) (beforePq : y.fork < .pq) :
    v.fork < .pq := by
  obtain ⟨-, post, -⟩ := run.contains_split step member
  exact Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq

/-- A property that each recorded reward and penalty keep holds through the rewards replay. -/
theorem replayRewards_induction {fork : Fork}
    -- A property of a replay.
    (P : BalanceReplay preset fork → Prop)
    -- Recording a reward to one validator keeps `P`.
    (rewarded : ∀ {pre post : BalanceReplay preset fork} {index : ValidatorIndex}
      {reward : Gwei}, P pre →
      recordBalance .rewards (fun _ => pure (reward.toNat, 0))
        (fun s => liftAccessor (increaseBalance s index reward)) pre = .ok post → P post)
    -- Recording a penalty or an inactivity penalty to one validator keeps `P`.
    (penalized : ∀ {source : BalanceSource} {pre post : BalanceReplay preset fork}
      {index : ValidatorIndex} {penalty : Gwei}, (source = .penalties ∨ source = .inactivity) →
      P pre → recordBalance source (fun _ => pure (0, penalty.toNat))
        (fun s => liftAccessor (decreaseBalance s index penalty)) pre = .ok post → P post)
    -- The replays before and after; `P` holds before.
    {pre post : BalanceReplay preset fork} (initial : P pre)
    -- At any fork, the replay of the rewards succeeds from `pre` with `post`.
    (ok : replayRewards (config := config) pre = .ok post) :
    -- `P` holds after.
    P post := by
  -- One pass of deltas records a reward and then a penalty for each validator.
  have deltas {source : BalanceSource} (penalty : source = .penalties ∨ source = .inactivity)
      (amounts : RewardsAndPenalties) {pre post : BalanceReplay preset fork}
      (initial : P pre) (ok : replayDeltas source amounts pre = .ok post) : P post := by
    refine foldlM_ok_invariant P (fun _ _ _ prior ok => ?_) initial ok
    simp only [bind_ok_iff] at ok
    obtain ⟨_, _, _, rewardOk, penaltyOk⟩ := ok
    exact penalized penalty (rewarded prior rewardOk) penaltyOk
  have passes {amounts : List RewardsAndPenalties} {f : _ → RewardsAndPenalties}
      {pre post : BalanceReplay preset fork} (initial : P pre)
      (ok : amounts.foldlM (fun pre p => replayDeltas .penalties (f p) pre) pre = .ok post) :
      P post :=
    foldlM_ok_invariant P (fun _ _ _ prior ok => deltas (.inl rfl) _ prior ok) initial ok
  unfold replayRewards at ok
  split at ok
  · cases ok; exact initial
  · simp only [bind_ok_iff] at ok
    obtain ⟨ordinary, _, inactivity, _, ok⟩ := ok
    split at ok
    · obtain ⟨middle, folded, last⟩ := bind_ok_iff.mp ok
      exact deltas (.inr rfl) _ (passes (f := id) initial folded) last
    · simp only [bind_ok_iff] at ok
      obtain ⟨rewards, _, rewarded, rewardOk, middle, folded, last⟩ := ok
      exact deltas (.inr rfl) _ (passes (deltas (.inl rfl) _ initial rewardOk) folded) last

/-- The rewards pass records reward, penalty and inactivity events only.

So a log with only those sources keeps only those sources. -/
theorem replayRewards_sources {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : ∀ e ∈ pre.2,
      e.source = .rewards ∨ e.source = .penalties ∨ e.source = .inactivity)
    (ok : replayRewards (config := config) pre = .ok post) :
    ∀ e ∈ post.2, e.source = .rewards ∨ e.source = .penalties ∨ e.source = .inactivity :=
  replayRewards_induction (fun pre => ∀ e ∈ pre.2,
      e.source = .rewards ∨ e.source = .penalties ∨ e.source = .inactivity)
    (fun held ok => by
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, rfl⟩ := ok
      intro e member
      rcases List.mem_append.mp member with old | new
      · exact held e old
      · obtain rfl := List.mem_singleton.mp new
        exact .inl rfl)
    (fun penalty held ok => by
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, rfl⟩ := ok
      intro e member
      rcases List.mem_append.mp member with old | new
      · exact held e old
      · obtain rfl := List.mem_singleton.mp new
        exact .inr penalty)
    initial ok

def EventsBounded (events : List (BalanceEvent preset)) : Prop :=
  ∀ event ∈ events, event.credits ≤ event.creditLimit ∧ event.debits ≤ event.debitLimit

private theorem eventsBounded_append {left right : List (BalanceEvent preset)}
    (first : EventsBounded left) (last : EventsBounded right) :
    EventsBounded (left ++ right) := by
  intro event member
  rcases List.mem_append.mp member with member | member
  · exact first event member
  · exact last event member

private theorem recordBalance_bounded {fork : Fork} (source : BalanceSource)
    (limits : BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (bound : ∀ s t credit debit, limits s = .ok (credit, debit) → action s = .ok t →
      balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit)
    {pre post : BalanceReplay preset fork} (initial : EventsBounded pre.2)
    (ok : recordBalance source limits action pre = .ok post) : EventsBounded post.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limitOk, after, actionOk, rfl⟩ := ok
  apply eventsBounded_append initial
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  exact bound pre.1 after credit debit limitOk actionOk

/-- The rewards replay records only bounded events. -/
theorem replayRewards_bounded {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : EventsBounded pre.2)
    (ok : replayRewards (config := config) pre = .ok post) : EventsBounded post.2 :=
  replayRewards_induction (fun pre => EventsBounded pre.2)
    (fun prior ok => recordBalance_bounded .rewards _ _ (fun _ _ _ _ limits action => by
      cases limits
      have bounds := credits_increase (liftAccessor_ok.mp action)
      exact ⟨bounds.1.le, bounds.2.le⟩) prior ok)
    (fun _ prior ok => recordBalance_bounded _ _ _ (fun _ _ _ _ limits action => by
      cases limits
      have bounds := debits_decrease (liftAccessor_ok.mp action)
      exact ⟨bounds.1.le, bounds.2⟩) prior ok) initial ok

private theorem replayDeltas_matches {fork : Fork} (source : BalanceSource)
    (deltas : RewardsAndPenalties) {pre post : BalanceReplay preset fork}
    (initial : BalancesMatch pre.1) (ok : replayDeltas source deltas pre = .ok post) :
    BalancesMatch post.1 := by
  apply foldlM_ok_invariant (fun pre => BalancesMatch pre.1) _ initial ok
  intro pre i post initial ok
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left', liftAccessor_ok] at ok
  obtain ⟨index, _, rewarded, rewardedOk, after, afterOk, rfl⟩ := ok
  obtain ⟨middle, rewardedOk, rfl⟩ := rewardedOk
  exact balancesMatch_of_sameSizes (sameSizes_decreaseBalance afterOk)
    (balancesMatch_of_sameSizes (sameSizes_increaseBalance rewardedOk) initial)

private theorem replayRewards_matches {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : BalancesMatch pre.1)
    (ok : replayRewards (config := config) pre = .ok post) : BalancesMatch post.1 := by
  simp only [replayRewards] at ok
  split at ok
  · cases ok
    exact initial
  · simp only [bind_ok_iff] at ok
    obtain ⟨ordinary, _, inactivity, _, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff] at ok
      obtain ⟨middle, folded, last⟩ := ok
      exact replayDeltas_matches _ _
        (foldlM_ok_invariant (fun pre => BalancesMatch pre.1)
          (fun _ _ _ h ok => replayDeltas_matches _ _ h ok) initial folded) last
    · simp only [bind_ok_iff] at ok
      obtain ⟨rewards, _, rewarded, rewardOk, middle, folded, last⟩ := ok
      exact replayDeltas_matches _ _
        (foldlM_ok_invariant (fun pre => BalancesMatch pre.1)
          (fun _ _ _ h ok => replayDeltas_matches _ _ h ok)
          (replayDeltas_matches _ _ initial rewardOk) folded) last

private theorem replayDeltas_indexable {fork : Fork} (source : BalanceSource)
    (deltas : RewardsAndPenalties) {pre post : BalanceReplay preset fork}
    (initial : pre.1.RegistryIndexable) (ok : replayDeltas source deltas pre = .ok post) :
    post.1.RegistryIndexable := by
  apply foldlM_ok_invariant (fun pre => pre.1.RegistryIndexable) _ initial ok
  intro pre i post initial ok
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left', liftAccessor_ok] at ok
  obtain ⟨index, _, rewarded, rewardedOk, after, afterOk, rfl⟩ := ok
  obtain ⟨middle, rewardedOk, rfl⟩ := rewardedOk
  unfold BeaconState.RegistryIndexable at initial ⊢
  rw [(sameSizes_decreaseBalance afterOk).1, (sameSizes_increaseBalance rewardedOk).1]
  exact initial

private theorem replayRewards_indexable {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : pre.1.RegistryIndexable)
    (ok : replayRewards (config := config) pre = .ok post) : post.1.RegistryIndexable := by
  simp only [replayRewards] at ok
  split at ok
  · cases ok
    exact initial
  · simp only [bind_ok_iff] at ok
    obtain ⟨ordinary, _, inactivity, _, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff] at ok
      obtain ⟨middle, folded, last⟩ := ok
      exact replayDeltas_indexable _ _
        (foldlM_ok_invariant (fun pre => pre.1.RegistryIndexable)
          (fun _ _ _ h ok => replayDeltas_indexable _ _ h ok) initial folded) last
    · simp only [bind_ok_iff] at ok
      obtain ⟨rewards, _, rewarded, rewardOk, middle, folded, last⟩ := ok
      exact replayDeltas_indexable _ _
        (foldlM_ok_invariant (fun pre => pre.1.RegistryIndexable)
          (fun _ _ _ h ok => replayDeltas_indexable _ _ h ok)
          (replayDeltas_indexable _ _ initial rewardOk) folded) last

/-- Every event of an epoch replay is bounded by its recorded limits.

The trace carries the bounds, the equal balance sizes and the 64-bit registry fit, step by step. -/
private theorem epochBalanceReplay_bounded {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork} (initial : BalancesMatch s)
    (indexable : s.RegistryIndexable)
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    EventsBounded post.2 := by
  let Holds (pre : BalanceReplay preset fork) : Prop :=
    BalancesMatch pre.1 ∧ EventsBounded pre.2 ∧ pre.1.RegistryIndexable
  -- Carrying passes keep the events, so only the sizes need a frame.
  have carry {pre post : BalanceReplay preset fork}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (frame : ∀ a b, action a = .ok b → BalancesMatch a → BalancesMatch b)
      (fit : ∀ a b, action a = .ok b → a.RegistryIndexable → b.RegistryIndexable)
      (held : Holds pre) (step : carryBalance action pre = .ok post) : Holds post := by
    simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨after, afterOk, rfl⟩ := step
    exact ⟨frame _ _ afterOk held.1, held.2.1, fit _ _ afterOk held.2.2⟩
  have single (event : BalanceEvent preset) (credits : event.credits ≤ event.creditLimit)
      (debits : event.debits ≤ event.debitLimit) : EventsBounded [event] := by
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    exact ⟨credits, debits⟩
  refine ((epochBalanceReplay_trace ok).transport (fun a b => Holds a → Holds b)
    (fun _ => id) (fun one two => two ∘ one) ?_ ⟨initial, by simp [EventsBounded], indexable⟩).2.1
  intro k member pre after step held
  cases k <;> simp only [epochReplayAction] at step
  case justification =>
    exact carry (fun _ _ ok => balancesMatch_of_sameSizes
      (sameSizes_processJustificationAndFinalization (config := config) ok))
      (fun _ _ ok fit => by
        unfold BeaconState.RegistryIndexable at fit ⊢
        rw [(sameSizes_processJustificationAndFinalization (config := config) ok).1]
        exact fit) held step
  case inactivity =>
    split at step
    · exact carry (fun _ _ ok => (frame_processInactivityUpdates ok).balancesMatch)
        (fun _ _ ok => (frame_processInactivityUpdates ok).registryIndexable) held step
    · cases step; exact held
  case rewards =>
    exact ⟨replayRewards_matches held.1 step, replayRewards_bounded held.2.1 step,
      replayRewards_indexable held.2.2 step⟩
  case registry =>
    exact carry (fun _ _ ok => (frame_processRegistryUpdates ok).balancesMatch)
      (fun _ _ ok => (frame_processRegistryUpdates ok).registryIndexable) held step
  case slashings =>
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨⟨credit, debit⟩, limitOk, slashed, slashedOk, rfl⟩ := step
    simp only [Prod.mk.injEq] at limitOk
    obtain ⟨limit, limitOk, rfl, rfl⟩ := limitOk
    obtain ⟨limit', limitOk', credits, debits⟩ :=
      delayed_slashing_bounds pre.1 slashed held.2.2 slashedOk
    obtain rfl := Except.ok.inj (limitOk.symm.trans limitOk')
    exact ⟨(frame_processSlashings slashedOk).balancesMatch held.1,
      eventsBounded_append held.2.1 (single _ credits.le debits),
      (frame_processSlashings slashedOk).registryIndexable held.2.2⟩
  case eth1Reset =>
    split at step
    · exact carry (fun _ _ ok => (frame_processEth1DataReset ok).balancesMatch)
        (fun _ _ ok => (frame_processEth1DataReset ok).registryIndexable) held step
    · cases step; exact held
  case pendingDeposits =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨deposited, depositedOk, rfl⟩ := step
      have bounds := pending_deposit_bound pre.1 deposited held.1 electra depositedOk
      exact ⟨(frame_processPendingDeposits depositedOk).balancesMatch held.1,
        eventsBounded_append held.2.1 (single _ bounds.2 bounds.1.le),
        (frame_processPendingDeposits depositedOk).registryIndexable held.2.2⟩
    · cases step; exact held
  case pendingConsolidations =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨consolidated, consolidatedOk, rfl⟩ := step
      have bounds := consolidation_transfer_bound pre.1 consolidated electra consolidatedOk
      exact ⟨(frame_processPendingConsolidations consolidatedOk).balancesMatch held.1,
        eventsBounded_append held.2.1 (single _ bounds.1 bounds.2),
        (frame_processPendingConsolidations consolidatedOk).registryIndexable held.2.2⟩
    · cases step; exact held
  all_goals simp [EpochStage.prefixStages] at member

private theorem deposit_bounds {fork : Fork} {s t : BeaconState preset fork}
    (matched : BalancesMatch s) (before : fork < .hegota) (deposit : Deposit)
    (ok : processDeposit config checks before s deposit = .ok t) :
    balanceCredits s t ≤ (if fork < .pectra then deposit.data.amount.toNat else 0) ∧
      balanceDebits s t ≤ 0 := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  let site := { s with eth1DepositIndex := fun _ => next }
  have matchedSite : BalancesMatch site := matched
  change applyDeposit config checks site _ _ _ _ = .ok t at applied
  rcases applyDeposit_cases applied with
    unchanged | ⟨electra, u, _, added, -, rfl⟩ | ⟨early, applied⟩
  · subst unchanged
    simp [balanceCredits, balanceDebits, actualBalanceAt, site]
  · have notEarly : ¬ fork < .pectra := Nat.not_lt.mpr electra
    simp only [notEarly, ↓reduceIte]
    rcases added with rfl | ⟨-, add⟩
    · simp [balanceCredits, balanceDebits, actualBalanceAt, site]
    have balances := (addValidatorToRegistry_push add matchedSite).2
    have point (j : Nat) : actualBalanceAt ⟨fork, u⟩ j = actualBalanceAt ⟨fork, s⟩ j := by
      simp only [actualBalanceAt, balances, site, Array.getElem?_push]
      split <;> simp_all
    have zero : balanceCredits s u = 0 ∧ balanceDebits s u = 0 := by
      simp [balanceCredits, balanceDebits, point]
    exact ⟨zero.1.le, zero.2.le⟩
  · have early : fork < .pectra := early
    have bounds := deposit_credit_bound site t matchedSite _ applied
    simpa only [early, ↓reduceIte, balanceCredits, balanceDebits, actualBalanceAt, site]
      using And.intro bounds.2 bounds.1.le

/-- A sync aggregate credits and debits at most the committee size times a reward and its share. -/
theorem sync_bounds_combined {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork ∧ fork < .pq)
    -- The sync aggregate of the block.
    (aggregate : SyncAggregate preset)
    -- The sync aggregate pass succeeds from `s` with `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- There are a participant reward `reward` and a proposer share `proposer` with these facts.
    ∃ reward proposer,
      -- The reward of a participant at `s` is `reward`.
      syncParticipantReward s = .ok reward ∧
      -- The share of the proposer, the reward times its weight over the rest, is `proposer`.
      liftAccessor (liftArith (do
        Uint64.divChecked (← Uint64.mulChecked reward PROPOSER_WEIGHT)
          (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT))) = Except.ok proposer ∧
      -- The credits are at most the committee size times the reward plus the share.
      balanceCredits s t ≤
        preset.SYNC_COMMITTEE_SIZE.toNat * (reward.toNat + proposer.toNat) ∧
      -- The debits are at most the committee size times the reward.
      balanceDebits s t ≤ preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat ∧
      -- Together they are at most the committee size times the reward plus the share.
      balanceCredits s t + balanceDebits s t ≤
        preset.SYNC_COMMITTEE_SIZE.toNat * (reward.toNat + proposer.toNat) := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok ok
  have folded := run.nextOk
  refine ⟨run.reward, run.proposerReward, run.rewardOk, run.proposerRewardOk, ?_⟩
  have fold (xs : List (ValidatorIndex × Bool)) (s t : BeaconState preset fork)
      (proposerIndex : Except AccessorError ValidatorIndex)
      (ok : xs.foldlM (applySyncReward run.reward run.proposerReward proposerIndex) s = .ok t) :
      t.balances.data.size = s.balances.data.size ∧
      balanceCredits s t ≤ xs.length * (run.reward.toNat + run.proposerReward.toNat) ∧
      balanceDebits s t ≤ xs.length * run.reward.toNat ∧
      balanceCredits s t + balanceDebits s t ≤
        xs.length * (run.reward.toNat + run.proposerReward.toNat) := by
    induction xs generalizing s with
    | nil => cases ok; simp [balanceCredits, balanceDebits]
    | cons x xs ih =>
      obtain ⟨u, one, rest⟩ := bind_ok_iff.mp ok
      have bounds := sync_reward_bounds s u run.reward run.proposerReward proposerIndex x one
      have sizes : u.balances.data.size = s.balances.data.size :=
        (sameSizes_applySyncReward one).2
      have tail := ih u rest
      have triangle := And.intro (credits_triangle s u t tail.1) (debits_triangle s u t sizes.symm)
      refine ⟨tail.1.trans sizes, ?_, ?_, ?_⟩ <;>
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;>
        split_ifs at bounds <;> omega
  have bounds := fold _ s run.next _ (by simpa only [← Array.foldlM_toList] using folded)
  have length : (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList.length ≤
      preset.SYNC_COMMITTEE_SIZE.toNat := by
    simp only [Array.length_toList, Array.size_zip]
    exact (Nat.min_le_right _ _).trans (by simp)
  exact ⟨bounds.2.1.trans (Nat.mul_le_mul_right _ length),
    bounds.2.2.1.trans (Nat.mul_le_mul_right _ length),
    bounds.2.2.2.trans (Nat.mul_le_mul_right _ length)⟩

/-- A proposer slashing moves balances within the limits of its proposer. -/
theorem proposer_slashing_bounds {fork : Fork} {s t : BeaconState preset fork}
    (sl : ProposerSlashing _) (ok : processProposerSlashing config checks s sl = .ok t) :
    ∃ credit debit,
      slashingLimits [sl.signedHeader1.message.proposerIndex] s = .ok (credit, debit) ∧
      balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  have slashed := slashValidator_of_processProposerSlashing ok
  have bounds := initial_slashing_bounds s t _ none _ run.proposerOk slashed
  refine ⟨_, _, ?_, bounds.2, bounds.1⟩
  simp [slashingLimits, run.proposerOk, run.slashable, List.mapM_cons, List.mapM_nil, liftAccessor,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The limits of a slashing read only the records of its indices and the current epoch. -/
private theorem slashingLimits_congr {fork : Fork} {s t : BeaconState preset fork}
    {indices : List ValidatorIndex} (same : ∀ j ∈ indices, getValidator t j = getValidator s j)
    (epoch : getCurrentEpoch t = getCurrentEpoch s) :
    slashingLimits indices t = slashingLimits indices s := by
  have mapped : indices.mapM (getValidator t) = indices.mapM (getValidator s) := by
    induction indices with
    | nil => rfl
    | cons j js ih =>
      simp only [List.mapM_cons, same j List.mem_cons_self,
        ih fun k member => same k (List.mem_cons_of_mem j member)]
  simp only [slashingLimits, mapped, epoch]

/-- The limits of a slashing add the limits of its first index, if it is slashable. -/
private theorem slashingLimits_cons {fork : Fork} {s : BeaconState preset fork}
    -- The first index, the other indices and a validator.
    {index : ValidatorIndex} {indices : List ValidatorIndex} {v : Validator}
    -- The first index names the validator `v` at `s`.
    (read : getValidator s index = .ok v)
    {credit debit : Nat}
    -- The limits of the other indices at `s` are `credit` and `debit`.
    (rest : slashingLimits indices s = .ok (credit, debit)) :
    -- The limits with the first index in front succeed.
    slashingLimits (index :: indices) s = .ok
      -- The credit adds the effective balance of `v` over the whistleblower quotient, if slashable.
      ((if isSlashableValidator v (getCurrentEpoch s) then v.effectiveBalance.toNat /
          (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
        else 0) + credit,
      -- The debit adds that balance over the minimum slashing penalty quotient, if slashable.
      (if isSlashableValidator v (getCurrentEpoch s) then v.effectiveBalance.toNat /
          (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
        else 0) + debit) := by
  simp only [slashingLimits, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at rest ⊢
  obtain ⟨validators, found, rest⟩ := rest
  refine ⟨v :: validators, by simp [List.mapM_cons, read, found, bind, Except.bind, pure,
    Except.pure], ?_⟩
  simp only [Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  by_cases slashable : isSlashableValidator v (getCurrentEpoch s) = true <;>
    simp [slashable]

/-- An attester slashing moves balances within the limits of its indices.

It marks each slashable index slashed. -/
theorem attester_slashing_bounds {fork : Fork} {s t : BeaconState preset fork}
    (sl : AttesterSlashing preset fork)
    (ok : processAttesterSlashing config checks s sl = .ok t) :
    ∃ credit debit, slashingLimits (slashingIndices sl) s = .ok (credit, debit) ∧
      balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit ∧
      ∀ i ∈ slashingIndices sl, ∀ v, getValidator s i = .ok v →
        isSlashableValidator v (getCurrentEpoch s) = true → slashedFlag t i = .ok true := by
  -- The indices are distinct, so each step reads its own record as it was at the input.
  have fold (indices : List ValidatorIndex) (distinct : indices.Nodup)
      (s t : BeaconState preset fork) (flag last : Bool)
      (ok : indices.foldlM (slashIfSlashable config) (s, flag) = .ok (t, last)) :
      ∃ credit debit, slashingLimits indices s = .ok (credit, debit) ∧
        balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit ∧
        t.balances.data.size = s.balances.data.size := by
    induction indices generalizing s flag with
    | nil =>
      cases ok
      exact ⟨0, 0, by simp [slashingLimits, liftAccessor, Except.mapError, pure,
        Except.pure, bind, Except.bind], by simp [balanceCredits],
        by simp [balanceDebits], rfl⟩
    | cons i indices ih =>
      obtain ⟨absent, distinct⟩ := List.nodup_cons.mp distinct
      obtain ⟨⟨u, flag'⟩, one, rest⟩ := bind_ok_iff.mp ok
      obtain ⟨run, cases⟩ := slashIfSlashable_cases one
      have read := run.validatorOk
      -- One step pays at most the limits of its index, and keeps the other records.
      have oneFacts :
          balanceCredits s u ≤ (if isSlashableValidator run.validator (getCurrentEpoch s) then
            run.validator.effectiveBalance.toNat /
              (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
            else 0) ∧
          balanceDebits s u ≤ (if isSlashableValidator run.validator (getCurrentEpoch s) then
            run.validator.effectiveBalance.toNat /
              (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
            else 0) ∧
          u.balances.data.size = s.balances.data.size ∧
          (∀ j ∈ indices, getValidator u j = getValidator s j) ∧
          getCurrentEpoch u = getCurrentEpoch s := by
        rcases cases with ⟨slashable, slashed, -⟩ | ⟨unslashable, rfl, -⟩
        · have bounds := initial_slashing_bounds s _ i none _ read slashed
          simp only [slashable, ↓reduceIte]
          refine ⟨bounds.2, bounds.1, (sameSizes_slashValidator slashed).2,
            fun j member => getValidator_slashValidator_of_ne slashed
              fun same => absent (same ▸ member), ?_⟩
          unfold getCurrentEpoch
          rw [(frame_slashValidator slashed).slot]
        · exact ⟨by simp [balanceCredits], by simp [balanceDebits], rfl, fun _ _ => rfl,
            rfl⟩
      obtain ⟨credits₁, debits₁, sizes₁, same, epoch⟩ := oneFacts
      obtain ⟨credit, debit, limits, credits, debits, sizes⟩ := ih distinct u flag' rest
      rw [slashingLimits_congr same epoch] at limits
      have triangle :=
        And.intro (credits_triangle s u t sizes) (debits_triangle s u t sizes₁.symm)
      exact ⟨_, _, slashingLimits_cons read limits, by omega, by omega, sizes.trans sizes₁⟩
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  have distinct : (slashingIndices sl).Nodup :=
    (sortedSet_sorted _).imp fun less => UInt64.ne_of_lt less
  obtain ⟨credit, debit, limits, credits, debits, -⟩ := fold _ distinct s t false true folded
  -- Each slashable index is slashed, as for any accepted attester slashing.
  exact ⟨credit, debit, limits, credits, debits, fun _ member _ found slashable =>
    processAttesterSlashing_slashed_of_slashable ok member found slashable⟩

private theorem slashingLimits_supported {fork : Fork} {s t : BeaconState preset fork}
    -- The indices of a slashing and its limits.
    {indices : List ValidatorIndex} {credit debit : Nat}
    -- The indices are distinct.
    (distinct : indices.Nodup)
    -- The limits of the indices at `s` are `credit` and `debit`.
    (limits : slashingLimits indices s = .ok (credit, debit))
    -- Each index whose validator is slashable at the current epoch of `s` is slashed in `t`.
    (support : ∀ i ∈ indices, ∀ v, getValidator s i = .ok v →
      isSlashableValidator v (getCurrentEpoch s) = true → slashedFlag t i = .ok true) :
    -- The credit is at most a sum over the registry positions of `s`.
    credit ≤ ∑ i ∈ Finset.range s.validators.data.size,
      -- A position counts when its validator is not slashed in `s` but slashed in `t`.
      if !(s.validators.data[i]?.map (·.slashed)).getD true &&
          (t.validators.data[i]?.map (·.slashed)).getD false then
        -- It adds its effective balance at `s` over the whistleblower quotient.
        effectiveAt ⟨fork, s⟩ i /
          (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0 := by
  let weight (i : Nat) := if !(s.validators.data[i]?.map (·.slashed)).getD true &&
      (t.validators.data[i]?.map (·.slashed)).getD false then effectiveAt ⟨fork, s⟩ i /
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0
  have bounded : credit ≤ (indices.map fun i => weight i.toNat).sum := by
    induction indices generalizing credit debit with
    | nil =>
      simp [slashingLimits, liftAccessor, Except.mapError, pure, Except.pure,
        bind, Except.bind] at limits
      simp [limits.1]
    | cons i rest ih =>
      have parsed := limits
      simp only [slashingLimits, List.mapM_cons, bind_ok_iff, liftAccessor_ok,
        pure, Except.pure, Except.ok.injEq] at parsed
      obtain ⟨validators, ⟨v, read, vs, reads, rfl⟩, value⟩ := parsed
      have tail : slashingLimits rest s = .ok
          (((vs.filter fun v => isSlashableValidator v (getCurrentEpoch s)).map fun v =>
            v.effectiveBalance.toNat /
              (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat).sum,
           ((vs.filter fun v => isSlashableValidator v (getCurrentEpoch s)).map fun v =>
            v.effectiveBalance.toNat /
              (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat).sum)
          := by
        simp [slashingLimits, reads, liftAccessor, Except.mapError]
      have restBound := ih (List.nodup_cons.mp distinct).2 tail
        (fun j mem => support j (List.mem_cons_of_mem i mem))
      have computed := slashingLimits_cons read tail
      cases Except.ok.inj (limits.symm.trans computed)
      simp only [List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ restBound
      split
      · rename_i slashable
        have flag := support i List.mem_cons_self v read slashable
        have found := getValidator_eq_ok_iff.mp read
        have marked : (t.validators.data[i.toNat]?.map (·.slashed)).getD false = true := by
          unfold slashedFlag at flag
          cases located : getValidator t i with
          | error err => simp [located, Except.map] at flag
          | ok w =>
            have marked : w.slashed = true := by simpa [located, Except.map] using flag
            simp [getValidator_eq_ok_iff.mp located, marked]
        have unmarked : v.slashed = false := by
          simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
          exact slashable.1.1
        simp [weight, found, marked, unmarked, effectiveAt]
      · exact Nat.zero_le _
  have unique : (indices.map UInt64.toNat).Nodup :=
    distinct.map (fun _ _ equal => UInt64.toNat_inj.mp equal)
  have mapped : (indices.map fun i => weight i.toNat) =
      (indices.map UInt64.toNat).map weight := by simp
  rw [mapped, ← List.sum_toFinset _ unique] at bounded
  apply bounded.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i member
    obtain ⟨index, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have parsed := limits
    simp only [slashingLimits, bind_ok_iff, liftAccessor_ok] at parsed
    obtain ⟨validators, reads, _⟩ := parsed
    obtain ⟨v, read⟩ := mapM_ok_of_mem reads index mem
    exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)).1
  · intros; exact Nat.zero_le _

/-- A slashing's credit limit is supported by the indices it newly slashes. -/
theorem slashingLimits_support {fork : Fork} {s t : BeaconState preset fork}
    -- The indices of a slashing and its limits.
    {indices : List ValidatorIndex} {credit debit : Nat}
    -- The indices are those of a proposer slashing that applies to `s` and gives `t`.
    (site :
    -- Or they are those of an attester slashing that applies to `s` and gives `t`.
    (∃ sl : ProposerSlashing _, indices = [sl.signedHeader1.message.proposerIndex] ∧
      processProposerSlashing config checks s sl = .ok t) ∨
      (∃ sl : AttesterSlashing preset fork, indices = slashingIndices sl ∧
        processAttesterSlashing config checks s sl = .ok t))
    -- The limits of the indices at `s` are `credit` and `debit`.
    (limits : slashingLimits indices s = .ok (credit, debit)) :
    -- The credit is at most a sum over the registry positions of `s`.
    credit ≤ ∑ i ∈ Finset.range s.validators.data.size,
      -- A position not slashed in `s` but slashed in `t` adds its effective balance at `s`.
      if !(s.validators.data[i]?.map (·.slashed)).getD true &&
          (t.validators.data[i]?.map (·.slashed)).getD false then effectiveAt ⟨fork, s⟩ i /
        -- That balance is divided by the whistleblower quotient.
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0 := by
  rcases site with ⟨sl, rfl, ok⟩ | ⟨sl, rfl, ok⟩
  · apply slashingLimits_supported (by simp) limits
    intro i member v read slashable
    obtain rfl := List.mem_singleton.mp member
    exact processProposerSlashing_slashed ok
  · apply slashingLimits_supported
      ((sortedSet_sorted _).imp fun less => UInt64.ne_of_lt less) limits
    exact (attester_slashing_bounds sl ok).choose_spec.choose_spec.2.2.2

private theorem consolidation_request_bounds {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (request : ConsolidationRequest)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    balanceCredits s t ≤ 0 ∧ balanceDebits s t ≤
      (match findValidatorByPubkey s request.sourcePubkey with
      | none => 0
      | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  have unchanged (same : t.balances = s.balances) : balanceCredits s t ≤ 0 ∧
      balanceDebits s t ≤ (match findValidatorByPubkey s request.sourcePubkey with
        | none => 0
        | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat) := by
    simp [balanceCredits, balanceDebits, actualBalanceAt, same]
  rcases consolidationRequest_cases ok with rfl | ⟨index, _, switch, ok⟩ |
    ⟨_, _, _, _, _, queued⟩
  · exact unchanged rfl
  · obtain ⟨i, found, value⟩ := Option.map_eq_some_iff.mp switch.first
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
    obtain ⟨queue, _⟩ := queueExcessActiveBalance_steps run.queuedOk
    have bounds := excess_queue_debit run.switched run.result electra index queue.balance
      queue.balanceOk run.queuedOk
    obtain ⟨_, switched⟩ := setValidator_ok run.switchedOk
    -- The new credentials keep the balances.
    have kept : run.switched.balances = s.balances := by
      rw [switched]
      rfl
    have actual : actualBalanceAt ⟨fork, s⟩ i.val = queue.balance.toNat := by
      have read := getBalance_eq_ok_iff.mp queue.balanceOk
      rw [kept, ← value] at read
      simp [actualBalanceAt, read]
    rw [found]
    dsimp only
    rw [actual]
    simpa only [balanceCredits, balanceDebits, actualBalanceAt, kept] using
      And.intro bounds.1.le bounds.2
  · exact unchanged (queueConsolidation_balances queued)

/-- A withdrawal request keeps the balances. -/
theorem coverage_withdrawal_request {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    t.balances = s.balances := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq exited).1
  · exact (requestPartialWithdrawal_kept withdrawn).2.1

/-- From Gloas, the withdrawals and the bid credit nothing and debit at most their limit. -/
private theorem gloas_execution_bounds {fork : Fork} {s t : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ∃ debit, gloasWithdrawalLimits gloas s = .ok (0, debit) ∧
      balanceCredits s t ≤ 0 ∧ balanceDebits s t ≤ debit := by
  simp only [processBlockExecution, gloas, ↓reduceDIte, bind_ok_iff] at ok
  obtain ⟨withdrawn, withdrawnOk, bidOk⟩ := ok
  -- The bid writes only the payments and the latest bid.
  obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq bidOk
  unfold gloasWithdrawalLimits
  simp only [processWithdrawals, gloas, ↓reduceDIte] at withdrawnOk
  by_cases full : isParentBlockFull s gloas = true
  · simp only [full, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at withdrawnOk
    obtain ⟨expected, expectedOk, applied⟩ := withdrawnOk
    obtain ⟨v, appliedOk, balances, _⟩ := applyExpectedWithdrawals_balances applied
    have bounds := withdrawal_debit_bound s v expected.withdrawals appliedOk
    -- From Gloas a withdrawal to a builder debits nothing.
    simp only [gloas, decide_true, Bool.true_and] at bounds
    refine ⟨((expected.withdrawals.toList.filter fun w => !isBuilderIndex w.validatorIndex).map
      fun w => w.amount.toNat).sum, by simp only [full, ↓reduceIte, expectedOk, bind,
      Except.bind, pure, Except.pure], ?_, ?_⟩
    · simpa only [balanceCredits, actualBalanceAt, balances] using bounds.1.le
    · simpa only [balanceDebits, actualBalanceAt, balances] using bounds.2
  · -- After an empty parent no withdrawal runs.
    simp only [full, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at withdrawnOk
    subst withdrawnOk
    refine ⟨0, by simp [full, pure, Except.pure], ?_, ?_⟩ <;>
      simp [balanceCredits, balanceDebits, actualBalanceAt]

private def ReplayBounded {fork : Fork} (pre : BalanceReplay preset fork) : Prop :=
  BalancesMatch pre.1 ∧ EventsBounded pre.2

private theorem carryBalance_bounded {fork : Fork}
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (preserves : ∀ s t, action s = .ok t → BalancesMatch s → BalancesMatch t)
    {pre post : BalanceReplay preset fork} (initial : ReplayBounded pre)
    (ok : carryBalance action pre = .ok post) : ReplayBounded post := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, afterOk, rfl⟩ := ok
  exact ⟨preserves pre.1 after afterOk initial.1, initial.2⟩

private theorem recordBalance_matched {fork : Fork}
    -- The source of the pass, its limits and its action.
    (source : BalanceSource)
    (limits : BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    -- The action keeps one balance for each validator.
    (preserves : ∀ s t, action s = .ok t → BalancesMatch s → BalancesMatch t)
    -- From one balance per validator, the action stays within the limits read at its input.
    (bound : ∀ s t credit debit, BalancesMatch s →
      limits s = .ok (credit, debit) → action s = .ok t →
      balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit)
    -- Before the pass, each validator has one balance and each event is within its limits.
    {pre post : BalanceReplay preset fork} (initial : ReplayBounded pre)
    -- The recorded pass succeeds from `pre` with `post`.
    (ok : recordBalance source limits action pre = .ok post) :
    -- After the pass, each validator has one balance and each event is within its limits.
    ReplayBounded post := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limitOk, after, actionOk, rfl⟩ := ok
  refine ⟨preserves pre.1 after actionOk initial.1, eventsBounded_append initial.2 ?_⟩
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  exact bound pre.1 after credit debit initial.1 limitOk actionOk

/-- From Gloas, the replay of a parent payload keeps a bounded replay bounded.

Each consolidation request credits nothing and debits at most the excess of its source. -/
private theorem parentBalanceReplay_bounded {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {pre post : BalanceReplay preset fork}
    (initial : ReplayBounded pre)
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    ReplayBounded post := by
  refine ⟨(frame_processParentExecutionPayload (parentBalanceReplay_parent ok)).balancesMatch
    initial.1, ?_⟩
  unfold parentBalanceReplay at ok
  obtain ⟨parented, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · cases ok
    exact initial.2
  -- The carries keep the events, and each request records one bounded event.
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at carriedOk last
  obtain ⟨middle, -, rfl⟩ := carriedOk
  obtain ⟨_, -, rfl⟩ := last
  refine foldlM_ok_invariant (b := (middle, pre.2)) (b' := recorded)
    (fun p : BalanceReplay preset fork => EventsBounded p.2)
    (fun _ request _ h step => ?_) initial.2 recordedOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨⟨credit, debit⟩, limitOk, after, actionOk, rfl⟩ := step
  refine eventsBounded_append h ?_
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  cases limitOk
  exact consolidation_request_bounds _ request actionOk

/-- A recorded proposer slashing keeps a bounded replay bounded. -/
private theorem replayBounded_proposer {fork : Fork} {pre post : BalanceReplay preset fork}
    (sl : ProposerSlashing _) (initial : ReplayBounded pre)
    (ok : recordBalance .slashings (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre = .ok post) : ReplayBounded post := by
  apply recordBalance_matched _ _ _ (fun _ _ ok => (frame_processProposerSlashing ok).balancesMatch)
    _ initial ok
  intro s t credit debit _ limits action
  obtain ⟨credit', debit', limits', bounds⟩ := proposer_slashing_bounds sl action
  cases Except.ok.inj (limits.symm.trans limits')
  exact bounds

/-- A recorded attester slashing keeps a bounded replay bounded. -/
private theorem replayBounded_attester {fork : Fork} {pre post : BalanceReplay preset fork}
    (sl : AttesterSlashing preset fork) (initial : ReplayBounded pre)
    (ok : recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre = .ok post) : ReplayBounded post := by
  apply recordBalance_matched _ _ _ (fun _ _ ok => (frame_processAttesterSlashing ok).balancesMatch)
    _ initial ok
  intro s t credit debit _ limits action
  obtain ⟨credit', debit', limits', bounds⟩ := attester_slashing_bounds sl action
  cases Except.ok.inj (limits.symm.trans limits')
  exact ⟨bounds.1, bounds.2.1⟩

/-- A recorded attestation keeps a bounded replay bounded. -/
private theorem replayBounded_attestation {fork : Fork} {pre post : BalanceReplay preset fork}
    {parent : Slot} (att : Attestation preset fork) (initial : ReplayBounded pre)
    (ok : recordBalance .rewards (fun site => do
        return (← attestationCredit config site att parent, 0))
      (processAttestation config checks · parent att) pre = .ok post) :
    ReplayBounded post := by
  apply recordBalance_matched _ _ _ (fun _ _ ok => (frame_processAttestation ok).balancesMatch)
    _ initial ok
  intro site t credit debit _ limits action
  obtain ⟨credit', limits', debits, credits⟩ := attestation_proposer_bound site t att parent action
  simp only [limits', bind, Except.bind, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at limits
  rcases limits with ⟨rfl, rfl⟩
  exact ⟨credits, debits.le⟩

/-- A recorded sync aggregate keeps a bounded replay bounded. -/
private theorem replayBounded_sync {fork : Fork} {pre post : BalanceReplay preset fork}
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} (initial : ReplayBounded pre)
    (ok : recordBalance .sync syncAggregateLimits
      (processSyncAggregate config checks · altair aggregate) pre = .ok post) :
    ReplayBounded post := by
  apply recordBalance_matched _ _ _ (fun _ _ ok => (frame_processSyncAggregate ok).balancesMatch)
    _ initial ok
  intro site t credit debit _ limits action
  obtain ⟨reward, proposer, rewardOk, proposerOk, credits, debits, -⟩ :=
    sync_bounds_combined _ _ action
  rw [syncAggregateLimits, rewardOk] at limits
  dsimp only [bind, Except.bind] at limits
  have shared : syncProposerReward reward = .ok proposer := proposerOk
  rw [shared] at limits
  simp only [pure, Except.pure, Except.ok.injEq] at limits
  cases limits
  exact ⟨credits, debits⟩

/-- Every event of a block replay is bounded by its recorded limits. -/
theorem blockBalanceReplay_bounded {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : EventsBounded post.2 := by
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have record {pre post : BalanceReplay preset fork} {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (preserves : ∀ s t, action s = .ok t → BalancesMatch s → BalancesMatch t)
      (bound : ∀ s t credit debit, BalancesMatch s →
        limits s = .ok (credit, debit) → action s = .ok t →
        balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit)
      (initial : ReplayBounded pre) (ok : recordBalance source limits action pre = .ok post) :
      ReplayBounded post := recordBalance_matched _ _ _ preserves bound initial ok
  have deposit {pre post : BalanceReplay preset fork} (dep : Deposit)
      (initial : ReplayBounded pre)
      (ok : recordBalance .deposits
        (fun _ => pure (if fork < .pectra then dep.data.amount.toNat else 0, 0))
        (processDeposit config checks before · dep) pre = .ok post) : ReplayBounded post := by
    apply record (fun _ _ ok => balancesMatch_processDeposit ok) _ initial ok
    intro site t credit debit matched limits action
    cases limits
    exact deposit_bounds matched before dep action
  have excess {pre post : BalanceReplay preset fork} (electra : .pectra ≤ fork)
      (request : ConsolidationRequest) (initial : ReplayBounded pre)
      (ok : recordBalance .excess (fun site => pure (0,
          match findValidatorByPubkey site request.sourcePubkey with
          | none => 0
          | some i => actualBalanceAt ⟨fork, site⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
        (processConsolidationRequest config · electra request) pre = .ok post) :
      ReplayBounded post := by
    apply record (fun _ _ ok =>
      balancesMatch_of_sameSizes (sameSizes_processConsolidationRequest ok)) _ initial ok
    intro site t credit debit _ limits action
    cases limits
    exact consolidation_request_bounds electra request action
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have headedBound := carryBalance_bounded _
    (fun _ _ ok => (frame_processBlockHeader ok).balancesMatch)
    ⟨matched, by simp [EventsBounded]⟩ headerOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at ok
    obtain ⟨executed, executionOk, rest⟩ := bind_ok_iff.mp ok
    have executedBound : ReplayBounded executed := by
      apply record (fun _ _ ok => (frame_processBlockExecution ok).balancesMatch) _
        headedBound executionOk
      intro site t credit debit _ limits action
      obtain ⟨debit', limits', credits, debits⟩ := execution_bounds early engine block.body
        bellatrix action
      cases Except.ok.inj (limits.symm.trans limits')
      exact ⟨credits, debits⟩
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at ok
    have rest := ok
    have executedBound := headedBound
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoBound := carryBalance_bounded _
      (fun _ _ ok => (frame_processRandao ok).balancesMatch) executedBound randaoOk
    have votedBound := carryBalance_bounded _
      (fun _ _ ok => (frame_processEth1Data ok).balancesMatch) randaoBound votedOk
    have proposedBound := foldlM_ok_invariant ReplayBounded
      (fun _ sl _ h ok => replayBounded_proposer sl h ok) votedBound proposedOk
    have attestedBound := foldlM_ok_invariant ReplayBounded
      (fun _ sl _ h ok => replayBounded_attester sl h ok) proposedBound attestedOk
    have rewardedBound := foldlM_ok_invariant ReplayBounded
      (fun _ att _ h ok => replayBounded_attestation att h ok) attestedBound rewardedOk
    have depositedBound := foldlM_ok_invariant ReplayBounded
      (fun _ dep _ h ok => deposit dep h ok) rewardedBound depositOk
    have exitedBound := carryBalance_bounded _ (fun _ _ ok h =>
      foldlM_ok_invariant BalancesMatch
        (fun _ _ _ h ok => (frame_processVoluntaryExit ok).balancesMatch h) h
        (by simpa only [← Array.foldlM_toList] using ok)) depositedBound exitOk
    have changedBound := carryBalance_bounded _ (fun _ _ ok =>
      processBlsToExecutionChanges_step_of (fun a b => BalancesMatch a → BalancesMatch b)
        (fun _ => id) (fun one two h => two (one h))
        (fun ok => (frame_processBlsToExecutionChange ok).balancesMatch) ok) exitedBound changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have requestedBound : ReplayBounded requested := by
        have depositsBound := carryBalance_bounded _ (fun _ _ ok h =>
          foldlM_ok_invariant BalancesMatch
            (fun _ _ _ h ok => (frame_processDepositRequest ok).balancesMatch h) h
            (by simpa only [← Array.foldlM_toList] using ok)) changedBound depositRequestOk
        have withdrawalsBound := carryBalance_bounded _ (fun _ _ ok h =>
          foldlM_ok_invariant BalancesMatch
            (fun _ _ _ h ok => (frame_processWithdrawalRequest ok).balancesMatch h) h
            (by simpa only [← Array.foldlM_toList] using ok)) depositsBound withdrawalOk
        exact foldlM_ok_invariant ReplayBounded
          (fun _ request _ h ok => excess electra request h ok) withdrawalsBound consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedBound := changedBound
    all_goals
      split at rest
      · exact (replayBounded_sync requestedBound rest).2
      · cases rest
        exact requestedBound.2

/-- From Gloas, every event of a block replay stays within its recorded limits. -/
theorem gloasBlockBalanceReplay_bounded {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : EventsBounded post.2 := by
  have carry {pre post : BalanceReplay preset fork}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (preserves : ∀ s t, action s = .ok t → BalancesMatch s → BalancesMatch t)
      (initial : ReplayBounded pre) (ok : carryBalance action pre = .ok post) :
      ReplayBounded post := carryBalance_bounded _ preserves initial ok
  unfold gloasBlockBalanceReplay at ok
  obtain ⟨paid, paidOk, ok⟩ := bind_ok_iff.mp ok
  -- Each consolidation request of the parent debits at most the excess of its source.
  have paidBound : ReplayBounded paid :=
    parentBalanceReplay_bounded ⟨matched, by simp [EventsBounded]⟩ paidOk
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have headedBound := carry (fun _ _ ok => (frame_processBlockHeader ok).balancesMatch)
    paidBound headerOk
  obtain ⟨executed, executionOk, ok⟩ := bind_ok_iff.mp ok
  -- The withdrawals debit at most the expected withdrawals of validators.
  have executedBound : ReplayBounded executed := by
    apply recordBalance_matched _ _ _
      (fun _ _ ok => (frame_processBlockExecution ok).balancesMatch) _ headedBound executionOk
    intro site t credit debit _ limits action
    obtain ⟨debit', limits', bounds⟩ := gloas_execution_bounds gloas action
    cases Except.ok.inj (limits.symm.trans limits')
    exact bounds
  obtain ⟨randao, randaoOk, ok⟩ := bind_ok_iff.mp ok
  have randaoBound := carry (fun _ _ ok => (frame_processRandao ok).balancesMatch)
    executedBound randaoOk
  obtain ⟨voted, votedOk, ok⟩ := bind_ok_iff.mp ok
  -- The vote runs only before Heze.
  have votedBound : ReplayBounded voted := by
    split at votedOk
    · exact carry (fun _ _ ok => (frame_processEth1Data ok).balancesMatch) randaoBound votedOk
    · cases votedOk
      exact randaoBound
  obtain ⟨proposed, proposedOk, ok⟩ := bind_ok_iff.mp ok
  have proposedBound := foldlM_ok_invariant ReplayBounded
    (fun _ sl _ h ok => replayBounded_proposer sl h ok) votedBound proposedOk
  obtain ⟨attested, attestedOk, ok⟩ := bind_ok_iff.mp ok
  have attestedBound := foldlM_ok_invariant ReplayBounded
    (fun _ sl _ h ok => replayBounded_attester sl h ok) proposedBound attestedOk
  obtain ⟨rewarded, rewardedOk, ok⟩ := bind_ok_iff.mp ok
  have rewardedBound := foldlM_ok_invariant ReplayBounded
    (fun _ att _ h ok => replayBounded_attestation att h ok) attestedBound rewardedOk
  obtain ⟨exited, exitOk, ok⟩ := bind_ok_iff.mp ok
  have exitedBound := carry (fun _ _ ok h =>
    foldlM_ok_invariant BalancesMatch
      (fun _ _ _ h ok => (frame_processVoluntaryExit ok).balancesMatch h) h
      (by simpa only [← Array.foldlM_toList] using ok)) rewardedBound exitOk
  obtain ⟨changed, changedOk, ok⟩ := bind_ok_iff.mp ok
  have changedBound := carry (fun _ _ ok =>
    processBlsToExecutionChanges_step_of (fun a b => BalancesMatch a → BalancesMatch b)
      (fun _ => id) (fun one two h => two (one h))
      (fun ok => (frame_processBlsToExecutionChange ok).balancesMatch) ok) exitedBound changedOk
  obtain ⟨witnessed, witnessedOk, ok⟩ := bind_ok_iff.mp ok
  -- A payload attestation changes nothing in the state.
  have witnessedBound := carry (fun a b ok h => by
    have same : b = a := foldlM_ok_rel (fun a b : BeaconState preset fork => b = a)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => processPayloadAttestation_eq ok)
      (by simpa only [← Array.foldlM_toList] using ok)
    exact same ▸ h) changedBound witnessedOk
  -- From PQ there is no sync aggregate, so the replay ends there.
  split at ok
  · exact (replayBounded_sync witnessedBound ok).2
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact witnessedBound.2

/-- The fork upgrades of a slot have a replay, and its events are bounded. -/
theorem upgradeBalanceReplay_bounded {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) :
    ∃ events, upgradeBalanceReplay (config := config) (checks := checks) s = .ok events ∧
      EventsBounded events := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp ok
    obtain ⟨rest, replay, bounded⟩ := ih next restOk
    rw [upgradeBalanceReplay]
    simp only [due, ↓reduceIte, nextOk, bind, Except.bind, replay]
    by_cases crossing : s.fork = .dencun
    · obtain ⟨fork, state⟩ := s
      dsimp only at crossing
      subst fork
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨after, upgraded, rfl⟩ := nextOk
      simp only [↓reduceIte, show Fork.pectra ≤ .pectra from Nat.le_refl _, ↓reduceDIte,
        pure, Except.pure, Except.ok.injEq, exists_eq_left']
      intro event member
      rcases List.mem_cons.mp member with rfl | member
      · have bound := electra_upgrade_debit state after upgraded
        exact ⟨bound.1.le, bound.2⟩
      · exact bounded event member
    · simpa only [crossing, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        exists_eq_left'] using bounded
  | case2 s due =>
    refine ⟨[], ?_, by simp [EventsBounded]⟩
    rw [upgradeBalanceReplay]
    simp [due, pure, Except.pure]

/-- The balance events of a slot, at every fork: its epoch passes, then its fork upgrades. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_slot_any_fork
    {x y : ForkedBeaconState preset}
    -- The slot, with its fork upgrades, takes `x` to `y`.
    (ok : advanceSlotAcross config checks x = .ok y)
    {events : List (BalanceEvent preset)}
    -- The slot step records the events `events`.
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    -- There are the state after the slot, the cached state and the events of the upgrades.
    ∃ (advanced cached : BeaconState preset x.fork) (crossings : List (BalanceEvent preset)),
      -- The slot, without its fork upgrades, gives `advanced`.
      advanceSlot config checks x.state = .ok advanced ∧
      -- The fork upgrades of `advanced` give `y`.
      processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y ∧
      -- The slot processing of `x` gives `cached`.
      processSlot x.state = .ok cached ∧
      -- The replay of the fork upgrades of `advanced` records the events `crossings`.
      upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩ =
        .ok crossings ∧
      -- In the first case, as at a slot not the last of its epoch, the cached balances stay.
      ((advanced.balances = cached.balances ∧
          -- The events are then those of the upgrades.
          events = crossings) ∨
        -- In the second case, the epoch passes run on the cached state.
        ∃ middle paid updated recorded,
          -- The epoch replay of the cached state ends at `middle` and records `recorded`.
          epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, recorded) ∧
          -- The builder payments follow the replay and take `middle` to `paid`.
          EpochStage.Edge config checks .payments middle paid ∧
          -- The payments keep the validators.
          paid.validators = middle.validators ∧
          -- The payments keep the balances.
          paid.balances = middle.balances ∧
          -- Before Gloas the payments keep the state.
          (x.fork < .glamsterdam → paid = middle) ∧
          -- The effective-balance updates run on the state after the payments and give `updated`.
          processEffectiveBalanceUpdates paid = .ok updated ∧
          -- The validators after the slot are those the updates give.
          advanced.validators = updated.validators ∧
          -- The balances after the slot are those of `middle`.
          advanced.balances = middle.balances ∧
          -- The events are those of the epoch replay, then those of the upgrades.
          events = recorded ++ crossings ∧
          -- The epoch passes run only at the last slot of an epoch: the next slot is some `next`.
          ∃ next : Slot,
            -- The slot `next` is the slot of `x` plus one.
            next.toNat = x.state.slot.toNat + 1 ∧
            -- The slot `next` is the slot of `advanced`.
            advanced.slot = next ∧
              -- The slot `next` is the first slot of an epoch.
              next % preset.SLOTS_PER_EPOCH = 0 ∧
                -- The epoch passes before the builder payments take the cached state to `middle`.
                epochBeforePayments config checks cached = .ok middle) := by
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨crossings, crossingOk, -⟩ := upgradeBalanceReplay_bounded upgrades
  obtain ⟨run, afterEq⟩ := advanceSlot_steps advanceOk
  have nextOk := run.liftedNextOk
  refine ⟨advanced, run.cached, crossings, advanceOk, upgrades, run.cachedOk, crossingOk, ?_⟩
  obtain ⟨last, epochOk⟩ | ⟨last, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · -- The epoch is cut at the payments; the stages before them have a replay.
    obtain ⟨middle, paid, head, paidOk, tail⟩ := processEpoch_cut .payments epochOk
    rw [stagesBefore_payments] at head
    obtain ⟨recorded, replay⟩ := epochReplay_of_trace head (fun _ member => member) []
    have recordOk : epochBalanceReplay (config := config) (checks := checks) run.cached =
        .ok (middle, recorded) := EpochTrace.run_ok_iff.mpr replay
    have cutOk : epochBeforePayments config checks run.cached = .ok middle :=
      (epochBeforePayments_eq_run config checks run.cached).trans (EpochTrace.run_ok_iff.mpr head)
    -- The payments change only the builder queues, and nothing before Gloas.
    have paidEdge := EpochStage.action_cases.mp paidOk
    have paidSame : paid.validators = middle.validators ∧ paid.balances = middle.balances ∧
        (x.fork < .glamsterdam → paid = middle) := by
      simp only [EpochStage.Edge] at paidEdge
      split at paidEdge
      · rename_i gloas
        rw [processBuilderPendingPayments_eq paidEdge]
        exact ⟨rfl, rfl, fun pre => absurd gloas (Nat.not_le_of_lt pre)⟩
      · subst paidEdge
        exact ⟨rfl, rfl, fun _ => rfl⟩
    -- No stage runs between the payments and the updates.
    obtain ⟨ready, updated, between, updatedOk, rest⟩ :=
      tail.cut_after (last := .effectiveBalances) (by decide)
    have readyEq : ready = paid := by
      rw [show EpochStage.stagesBetween .payments .effectiveBalances = [] from rfl] at between
      cases between
      rfl
    rw [readyEq] at updatedOk
    have updatedEdge := EpochStage.action_cases.mp updatedOk
    have kept := balanceDrift_late rest
    have validators : updated.validators = run.epoched.validators := kept.1.symm
    have balances : middle.balances = run.epoched.balances :=
      (paidSame.2.1.symm.trans (processEffectiveBalanceUpdates_balances updatedEdge).symm).trans
        kept.2.symm
    refine .inr ⟨middle, paid, updated, recorded, recordOk, paidEdge, paidSame.1, paidSame.2.1,
      paidSame.2.2, updatedEdge, ?_, ?_, Except.ok.inj
      (replayed.symm.trans (Step.balanceEvents_epoch_slot ok run.cachedOk nextOk last recordOk
        advanceOk crossingOk)), run.next, ?_, ?_, last, cutOk⟩
    · rw [afterEq]
      exact validators.symm
    · rw [afterEq]
      exact balances.symm
    · exact run.next_toNat
    · rw [afterEq]
  · refine .inl ⟨by rw [afterEq, AdvanceSlotRun.result, same], ?_⟩
    simpa [Step.balanceEvents, run.cachedOk, nextOk, last, advanceOk, crossingOk,
      pure, Except.pure, bind, Except.bind] using replayed.symm

/-- The balance events of a slot, before Heze: its epoch passes, then its fork upgrades. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_slot_of_lt_hegota
    {x y : ForkedBeaconState preset}
    -- The slot, with its fork upgrades, takes `x` to `y`.
    (ok : advanceSlotAcross config checks x = .ok y)
    -- The fork after the slot is before Heze.
    (_early : y.fork < .hegota)
    {events : List (BalanceEvent preset)}
    -- The slot step records the events `events`.
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    -- There are the state after the slot, the cached state and the events of the upgrades.
    ∃ (advanced cached : BeaconState preset x.fork) (crossings : List (BalanceEvent preset)),
      -- The slot, without its fork upgrades, gives `advanced`.
      advanceSlot config checks x.state = .ok advanced ∧
      -- The fork upgrades of `advanced` give `y`.
      processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y ∧
      -- The slot processing of `x` gives `cached`.
      processSlot x.state = .ok cached ∧
      -- The replay of the fork upgrades of `advanced` records the events `crossings`.
      upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩ =
        .ok crossings ∧
      -- In the first case, as at a slot not the last of its epoch, the cached balances stay.
      ((advanced.balances = cached.balances ∧
          -- The events are then those of the upgrades.
          events = crossings) ∨
        -- In the second case, the epoch passes run on the cached state.
        ∃ middle paid updated recorded,
          -- The epoch replay of the cached state ends at `middle` and records `recorded`.
          epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, recorded) ∧
          -- The builder payments follow the replay and take `middle` to `paid`.
          EpochStage.Edge config checks .payments middle paid ∧
          -- The payments keep the validators.
          paid.validators = middle.validators ∧
          -- The payments keep the balances.
          paid.balances = middle.balances ∧
          -- Before Gloas the payments keep the state.
          (x.fork < .glamsterdam → paid = middle) ∧
          -- The effective-balance updates run on the state after the payments and give `updated`.
          processEffectiveBalanceUpdates paid = .ok updated ∧
          -- The validators after the slot are those the updates give.
          advanced.validators = updated.validators ∧
          -- The balances after the slot are those of `middle`.
          advanced.balances = middle.balances ∧
          -- The events are those of the epoch replay, then those of the upgrades.
          events = recorded ++ crossings ∧
          -- The epoch passes run only at the last slot of an epoch: the next slot is some `next`.
          ∃ next : Slot,
            -- The slot `next` is the slot of `x` plus one.
            next.toNat = x.state.slot.toNat + 1 ∧
            -- The slot `next` is the slot of `advanced`.
            advanced.slot = next ∧
              -- The slot `next` is the first slot of an epoch.
              next % preset.SLOTS_PER_EPOCH = 0 ∧
                -- The epoch passes before the builder payments take the cached state to `middle`.
                epochBeforePayments config checks cached = .ok middle) :=
  Step.balanceEvents_slot_any_fork ok replayed

/-- The balance events of a slot, before Gloas: its epoch passes, then its fork upgrades. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_slot {x y : ForkedBeaconState preset}
    -- The slot, with its fork upgrades, takes `x` to `y`.
    (ok : advanceSlotAcross config checks x = .ok y)
    -- The fork after the slot is before Gloas.
    (early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)}
    -- The slot step records the events `events`.
    (replayed : (Step.slot ok).balanceEvents = .ok events) :
    -- There are the state after the slot, the cached state and the events of the upgrades.
    ∃ (advanced cached : BeaconState preset x.fork) (crossings : List (BalanceEvent preset)),
      -- The slot, without its fork upgrades, gives `advanced`.
      advanceSlot config checks x.state = .ok advanced ∧
      -- The fork upgrades of `advanced` give `y`.
      processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y ∧
      -- The slot processing of `x` gives `cached`.
      processSlot x.state = .ok cached ∧
      -- The replay of the fork upgrades of `advanced` records the events `crossings`.
      upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩ =
        .ok crossings ∧
      -- In the first case, as at a slot not the last of its epoch, the cached balances stay.
      ((advanced.balances = cached.balances ∧
          -- The events are then those of the upgrades.
          events = crossings) ∨
        -- In the second case, the epoch passes run on the cached state.
        ∃ middle updated recorded,
          -- The epoch replay of the cached state ends at `middle` and records `recorded`.
          epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, recorded) ∧
          -- The epoch passes end at the input `middle` of the effective-balance updates.
          processEffectiveBalanceUpdates middle = .ok updated ∧
          -- The updates give the validators after the slot.
          advanced.validators = updated.validators ∧
          -- The balances after the slot are those of `middle`.
          advanced.balances = middle.balances ∧
          -- The events are those of the epoch replay, then those of the upgrades.
          events = recorded ++ crossings ∧
          -- The epoch passes run only at the last slot of an epoch: the next slot is some `next`.
          ∃ next : Slot,
            -- The slot `next` is the slot of `x` plus one.
            next.toNat = x.state.slot.toNat + 1 ∧
            -- The slot `next` is the slot of `advanced`.
            advanced.slot = next ∧
              -- The slot `next` is the first slot of an epoch.
              next % preset.SLOTS_PER_EPOCH = 0 ∧
                -- The epoch passes before the builder payments take the cached state to `middle`.
                epochBeforePayments config checks cached = .ok middle) := by
  obtain ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk, kept |
      ⟨middle, paid, updated, recorded, recordOk, -, -, -, same, updatedOk, rest⟩⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  · exact ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk, .inl kept⟩
  · have kept := same (Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le early)
    subst paid
    exact ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk,
      .inr ⟨middle, updated, recorded, recordOk, updatedOk, rest⟩⟩

private theorem stepBalanceEvents_bounded {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (matched : BalancesMatch x.state)
    (indexable : x.state.RegistryIndexable) :
    ∃ events, step.balanceEvents = .ok events ∧ EventsBounded events := by
  cases step with
  | @block fork _ _ engine signed due ok =>
    by_cases pre : fork < .glamsterdam
    · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨events, replay⟩ :=
        blockBalanceReplay_result _ _ pre engine signed.message blockRun.processedOk
      refine ⟨events, ?_, blockBalanceReplay_bounded pre engine signed.message matched replay⟩
      simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind, pure,
        Except.pure]
    · have gloas : .glamsterdam ≤ fork := Nat.le_of_not_lt pre
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨events, replay⟩ := gloasBlockBalanceReplay_result _ _ gloas engine
        signed.message blockRun.processedOk
      refine ⟨events, ?_,
        gloasBlockBalanceReplay_bounded gloas engine signed.message matched replay⟩
      simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind, pure,
        Except.pure]
  | slot ok =>
    obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨crossings, crossingOk, crossingBound⟩ := upgradeBalanceReplay_bounded upgrades
    obtain ⟨run, -⟩ := advanceSlot_steps advanceOk
    have nextOk := run.liftedNextOk
    have cachedMatch := (frame_processSlot run.cachedOk).balancesMatch matched
    have cachedIndexable := (frame_processSlot run.cachedOk).registryIndexable indexable
    obtain ⟨last, epochOk⟩ | ⟨last, _⟩ := processEpochIfLastSlot_cases run.epochedOk
    · -- The stages before the payments run at every fork.
      obtain ⟨middle, paid, head, -, -⟩ := processEpoch_cut .payments epochOk
      rw [stagesBefore_payments] at head
      obtain ⟨events, replay⟩ := epochReplay_of_trace head (fun _ member => member) []
      have replayOk : epochBalanceReplay (config := config) (checks := checks) run.cached =
          .ok (middle, events) := by
        simp only [epochBalanceReplay, EpochTrace.run_ok_iff.mpr replay]
      refine ⟨events ++ crossings, ?_, eventsBounded_append
        (epochBalanceReplay_bounded cachedMatch cachedIndexable replayOk) crossingBound⟩
      simp only [Step.balanceEvents, run.cachedOk, nextOk, last, ↓reduceIte, replayOk, advanceOk,
        crossingOk, bind, Except.bind, pure, Except.pure]
    · refine ⟨crossings, ?_, crossingBound⟩
      simp [Step.balanceEvents, run.cachedOk, nextOk, last, advanceOk, crossingOk,
        pure, Except.pure, bind, Except.bind]

/-- At every fork, a run from genesis has a replay, and every event stays within its own limits.

No caller supplies a credit or a debit cap. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_bounded_any_fork
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g) (high : Nat) :
    ∃ events, tail.balanceEvents high = .ok events ∧ EventsBounded events := by
  induction tail with
  | nil => exact ⟨[], rfl, by simp [EventsBounded]⟩
  | @snoc middle last pre step ih =>
    obtain ⟨prior, priorOk, priorBound⟩ := ih
    by_cases selected : (getCurrentEpoch middle.state).toNat ≤ high + 1
    · obtain ⟨added, addedOk, addedBound⟩ := stepBalanceEvents_bounded step
        (run_justified_separated (shared.append pre) genesis).1.balancesMatch
        (run_justified_separated (shared.append pre) genesis).1.registryIndexable
      refine ⟨prior ++ added, ?_, eventsBounded_append priorBound addedBound⟩
      simp [Run.balanceEvents, priorOk, selected, addedOk, pure, Except.pure, bind, Except.bind]
    · refine ⟨prior, ?_, priorBound⟩
      simp [Run.balanceEvents, priorOk, selected, pure, Except.pure, bind, Except.bind]

/-- Before Heze, the replay of a run from genesis succeeds, and every event stays within its limits.

No caller supplies a credit or a debit cap. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_bounded_of_lt_hegota
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (_early : y.fork < .hegota) (high : Nat) :
    ∃ events, tail.balanceEvents high = .ok events ∧ EventsBounded events :=
  shared.balanceEvents_bounded_any_fork tail genesis high

/-- Before Gloas, a run from genesis has a replay, and every event stays within its own limits.

No caller supplies a credit or a debit cap. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_bounded {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (early : y.fork < .glamsterdam) (high : Nat) :
    ∃ events, tail.balanceEvents high = .ok events ∧ EventsBounded events :=
  shared.balanceEvents_bounded_of_lt_hegota tail genesis (Nat.lt_trans early (by decide)) high

/-- Every step has a replay of its balance events, at every fork.

A block uses the replay of its fork; a slot replays the epoch stages before the payments. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_ok_any_fork
    {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    ∃ events, step.balanceEvents = .ok events := by
  cases step with
  | @block fork _ _ engine signed due ok =>
    by_cases pre : fork < .glamsterdam
    · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨events, replay⟩ :=
        blockBalanceReplay_result _ _ pre engine signed.message blockRun.processedOk
      refine ⟨events, ?_⟩
      simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind, pure,
        Except.pure]
    · have gloas : .glamsterdam ≤ fork := Nat.le_of_not_lt pre
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨events, replay⟩ := gloasBlockBalanceReplay_result _ _ gloas engine
        signed.message blockRun.processedOk
      refine ⟨events, ?_⟩
      simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind, pure,
        Except.pure]
  | slot ok =>
    obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
    obtain ⟨run, -⟩ := advanceSlot_steps advanceOk
    have nextOk := run.liftedNextOk
    obtain ⟨last, epochOk⟩ | ⟨last, _⟩ := processEpochIfLastSlot_cases run.epochedOk
    · -- The stages before the payments run at every fork.
      obtain ⟨middle, paid, head, -, -⟩ := processEpoch_cut .payments epochOk
      rw [stagesBefore_payments] at head
      obtain ⟨added, replay⟩ := epochReplay_of_trace head (fun _ member => member) []
      exact ⟨added ++ crossings, by simp only [Step.balanceEvents, run.cachedOk, nextOk, last,
        ↓reduceIte, epochBalanceReplay, EpochTrace.run_ok_iff.mpr replay, advanceOk, crossingOk,
        bind, Except.bind, pure, Except.pure]⟩
    · exact ⟨[] ++ crossings, by simp only [Step.balanceEvents, run.cachedOk, nextOk, last,
        ↓reduceIte, advanceOk, crossingOk, bind, Except.bind, pure, Except.pure]⟩

/-- Every step that ends before Heze has a replay of its balance events. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_ok_of_lt_hegota
    {x y : ForkedBeaconState preset} (step : Step config checks x y) (_early : y.fork < .hegota) :
    ∃ events, step.balanceEvents = .ok events :=
  step.balanceEvents_ok_any_fork

/-- Every step that ends before Gloas has a replay of its balance events. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_ok {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : y.fork < .glamsterdam) :
    ∃ events, step.balanceEvents = .ok events :=
  step.balanceEvents_ok_of_lt_hegota (Nat.lt_trans early (by decide))

/-- Every run has a replay of its balance events, at every fork and for every horizon.

So a premise that names the replay of a run always holds for some list of events. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_ok_any_fork
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (high : Nat) : ∃ events, run.balanceEvents high = .ok events := by
  induction run with
  | nil => exact ⟨[], rfl⟩
  | snoc pre step ih =>
    obtain ⟨prior, priorOk⟩ := ih
    obtain ⟨added, addedOk⟩ := step.balanceEvents_ok_any_fork
    simp only [Run.balanceEvents, priorOk, addedOk, bind, Except.bind, pure, Except.pure]
    split <;> exact ⟨_, rfl⟩

/-- Every run that ends before Heze has a replay of its balance events, for every horizon.

So a premise that names the replay of such a run always holds for some list of events. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_ok_of_lt_hegota
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (_early : y.fork < .hegota)
    (high : Nat) : ∃ events, run.balanceEvents high = .ok events :=
  run.balanceEvents_ok_any_fork high

/-- Every run that ends before Gloas has a replay of its balance events, for every horizon. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_ok {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (early : y.fork < .glamsterdam) (high : Nat) :
    ∃ events, run.balanceEvents high = .ok events :=
  run.balanceEvents_ok_of_lt_hegota (Nat.lt_trans early (by decide)) high

/-- The credit or the debit of validator `i` between two states. -/
def coverageDelta (debit : Bool) (x y : ForkedBeaconState preset) (i : Nat) : Nat :=
  if debit then actualBalanceAt x i - actualBalanceAt y i
  else actualBalanceAt y i - actualBalanceAt x i

/-- The events cover each credit and each debit between two states, per validator. -/
def Coverage (x y : ForkedBeaconState preset)
    (events : List (BalanceEvent preset)) : Prop :=
  ∀ debit i, coverageDelta debit x y i ≤
    (events.map fun e => coverageDelta debit e.before e.after i).sum

/-- No events cover a state to itself. -/
theorem coverage_refl (x : ForkedBeaconState preset) : Coverage x x [] := by
  intro debit i
  cases debit <;> simp [coverageDelta]

/-- The events of a replay in order, from `x` to `y`.

The first event starts at the balances of `x`, and each later one where the one before ends.

The balances of `y` are those where the last event ends, or those of `x` without events. -/
private def BalanceChain (x y : ForkedBeaconState preset) : List (BalanceEvent preset) → Prop
  | [] => ∀ i, actualBalanceAt y i = actualBalanceAt x i
  | event :: rest => (∀ i, actualBalanceAt event.before i = actualBalanceAt x i) ∧
      BalanceChain event.after y rest

private theorem BalanceChain.refl (x : ForkedBeaconState preset) : BalanceChain x x [] :=
  fun _ => rfl

private theorem balanceChain_event (event : BalanceEvent preset) :
    BalanceChain event.before event.after [event] :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private theorem balanceChain_append {x y z : ForkedBeaconState preset}
    {left right : List (BalanceEvent preset)} (first : BalanceChain x y left)
    (last : BalanceChain y z right) : BalanceChain x z (left ++ right) := by
  induction left generalizing x with
  | nil =>
    cases right with
    | nil => exact fun i => (last i).trans (first i)
    | cons event rest => exact ⟨fun i => (last.1 i).trans (first i), last.2⟩
  | cons event rest ih => exact ⟨first.1, ih first.2⟩

private theorem balanceChain_same {fork : Fork} {s t : BeaconState preset fork}
    (same : t.balances = s.balances) : BalanceChain ⟨fork, s⟩ ⟨fork, t⟩ [] := by
  intro i
  simp [actualBalanceAt, same]

/-- Events in order cover each credit and each debit between their two ends. -/
private theorem BalanceChain.coverage {x y : ForkedBeaconState preset}
    {events : List (BalanceEvent preset)} (chain : BalanceChain x y events) :
    Coverage x y events := by
  induction events generalizing x with
  | nil =>
    intro debit i
    cases debit <;> simp [coverageDelta, chain i]
  | cons event rest ih =>
    intro debit i
    have start := chain.1 i
    have later := ih chain.2 debit i
    simp only [List.map_cons, List.sum_cons]
    cases debit <;> simp only [coverageDelta, Bool.false_eq_true, ↓reduceIte] at later ⊢ <;>
      omega

/-- The events of a replay cover the balance changes from its start. -/
abbrev ReplayCoverage {fork : Fork} (start : BeaconState preset fork)
    (pre : BalanceReplay preset fork) : Prop := Coverage ⟨fork, start⟩ ⟨fork, pre.1⟩ pre.2

private abbrev ReplayChain {fork : Fork} (start : BeaconState preset fork)
    (pre : BalanceReplay preset fork) : Prop := BalanceChain ⟨fork, start⟩ ⟨fork, pre.1⟩ pre.2

private theorem balanceChain_record {fork : Fork} {start : BeaconState preset fork}
    {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : ReplayChain start pre)
    (ok : recordBalance source limits action pre = .ok post) : ReplayChain start post := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, _, after, _, rfl⟩ := ok
  exact balanceChain_append initial (balanceChain_event _)

/-- The rewards replay appends its events in order, from the state where it starts. -/
private theorem replayRewards_chain {fork : Fork} {pre post : BalanceReplay preset fork}
    (ok : replayRewards (config := config) pre = .ok post) :
    ∃ added, post.2 = pre.2 ++ added ∧ ReplayChain pre.1 (post.1, added) := by
  refine replayRewards_induction
    (fun next => ∃ added, next.2 = pre.2 ++ added ∧ ReplayChain pre.1 (next.1, added))
    (fun prior ok => ?_) (fun _ prior ok => ?_) ⟨[], by simp, .refl _⟩ ok
  all_goals
    obtain ⟨added, events, chain⟩ := prior
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, after, _, rfl⟩ := ok
    exact ⟨added ++ [_], by rw [events, List.append_assoc],
      balanceChain_append chain (balanceChain_event _)⟩

/-- The rewards replay extends the coverage. -/
theorem coverage_rewards {fork : Fork} {start : BeaconState preset fork}
    {pre post : BalanceReplay preset fork} (initial : ReplayCoverage start pre)
    (ok : replayRewards (config := config) pre = .ok post) : ReplayCoverage start post := by
  obtain ⟨added, events, chain⟩ := replayRewards_chain ok
  intro debit i
  have one := initial debit i
  have two := chain.coverage debit i
  rw [events, List.map_append, List.sum_append]
  cases debit <;> simp only [coverageDelta, Bool.false_eq_true, ↓reduceIte] at one two ⊢ <;>
    omega
private theorem balanceChain_carry {fork : Fork} {start : BeaconState preset fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    (keeps : ∀ s t, action s = .ok t → t.balances = s.balances)
    {pre post : BalanceReplay preset fork} (initial : ReplayChain start pre)
    (ok : carryBalance action pre = .ok post) : ReplayChain start post := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, actionOk, rfl⟩ := ok
  simpa only [List.append_nil] using
    balanceChain_append initial (balanceChain_same (keeps _ _ actionOk))

theorem coverage_exit {fork : Fork} {s t : BeaconState preset fork}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) :
    t.balances = s.balances := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · rfl
  · obtain ⟨_, rfl⟩ := setValidator_ok set
    exact (exitQueue_validators_removed queue).2

private theorem coverage_fold_keeps {fork : Fork} {α ε : Type}
    {action : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s a t, action s a = .ok t → t.balances = s.balances)
    {s t : BeaconState preset fork} {xs : List α} (ok : xs.foldlM action s = .ok t) :
    t.balances = s.balances :=
  foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
    (fun _ => rfl) (fun one two => two.trans one) keeps ok

/-- The events of an epoch replay cover every balance change from its start.

The replay trace carries the coverage, one replay step at a time. -/
private theorem coverage_epoch {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    ReplayChain s post := by
  refine (epochBalanceReplay_trace ok).transport
    (fun a b => ReplayChain s a → ReplayChain s b) (fun _ => id)
    (fun one two => two ∘ one) ?_ (BalanceChain.refl ⟨fork, s⟩ : ReplayChain s (s, []))
  intro k member pre after step held
  -- Justification, inactivity and the eth1 reset keep the balances, as epoch stages.
  cases k <;> simp only [epochReplayAction] at step
  case justification =>
    exact balanceChain_carry (fun _ _ ok => EpochStage.Edge.balances_eq (config := config)
      (checks := checks) (stage := .justification) ok
      ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩) held step
  case inactivity =>
    split at step
    · rename_i altair
      exact balanceChain_carry (fun _ _ ok => EpochStage.Edge.balances_eq (checks := checks)
        (stage := .inactivity) (by simp only [EpochStage.Edge, altair, ↓reduceDIte]; exact ok)
        ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩) held step
    · cases step; exact held
  case rewards =>
    obtain ⟨added, events, chain⟩ := replayRewards_chain step
    rw [ReplayChain, events]
    exact balanceChain_append held chain
  case registry => exact balanceChain_carry (fun _ _ => processRegistryUpdates_balances) held step
  case slashings => exact balanceChain_record held step
  case eth1Reset =>
    split at step
    · rename_i before
      exact balanceChain_carry (fun _ _ ok => EpochStage.Edge.balances_eq (config := config)
        (checks := checks) (stage := .eth1Reset)
        (by simp only [EpochStage.Edge, before, ↓reduceDIte]; exact ok)
        ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩) held step
    · cases step; exact held
  case pendingDeposits =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨deposited, _, rfl⟩ := step
      exact balanceChain_append held (balanceChain_event
        ⟨.deposits, ⟨fork, pre.1⟩, ⟨fork, deposited⟩,
        consumedDeposits pre.1 deposited electra, 0⟩)
    · cases step; exact held
  case pendingConsolidations =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨consolidated, _, rfl⟩ := step
      exact balanceChain_append held (balanceChain_event ⟨.consolidations, ⟨fork, pre.1⟩,
        ⟨fork, consolidated⟩, consumedConsolidations pre.1 consolidated electra,
        consumedConsolidations pre.1 consolidated electra⟩)
    · cases step; exact held
  all_goals simp [EpochStage.prefixStages] at member

/-- A voluntary exit keeps the balances. -/
private theorem coverage_voluntary {fork : Fork} {s t : BeaconState preset fork}
    {signed : SignedVoluntaryExit} (ok : processVoluntaryExit config checks s signed = .ok t) :
    t.balances = s.balances :=
  coverage_exit (processVoluntaryExit_initiates ok)

/-- A BLS-to-execution change keeps the balances. -/
theorem coverage_bls {fork : Fork} {s t : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    t.balances = s.balances := by
  rw [processBlsToExecutionChange_frame ok]

private theorem coverage_block {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : ReplayChain s post := by
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have headedCover := balanceChain_carry (fun a b action => by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq action
    rfl) (BalanceChain.refl ⟨fork, s⟩ : ReplayChain s (s, [])) headerOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at ok
    obtain ⟨executed, executionOk, rest⟩ := bind_ok_iff.mp ok
    have executedCover := balanceChain_record headedCover executionOk
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at ok
    have rest := ok
    have executedCover := headedCover
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoCover := balanceChain_carry (fun a b action => by
      simp only [processRandao, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at action
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := action
      rfl) executedCover randaoOk
    have votedCover := balanceChain_carry (fun a b action => by
      simp only [processEth1Data] at action
      split at action
      · obtain ⟨_, _, action⟩ := bind_ok_iff.mp action
        split at action <;> cases action <;> rfl
      · cases action) randaoCover votedOk
    have proposedCover := foldlM_ok_invariant (ReplayChain s)
      (fun _ _ _ h ok => balanceChain_record h ok) votedCover proposedOk
    have attestedCover := foldlM_ok_invariant (ReplayChain s)
      (fun _ _ _ h ok => balanceChain_record h ok) proposedCover attestedOk
    have rewardedCover := foldlM_ok_invariant (ReplayChain s)
      (fun _ _ _ h ok => balanceChain_record h ok) attestedCover rewardedOk
    have depositedCover := foldlM_ok_invariant (ReplayChain s)
      (fun _ _ _ h ok => balanceChain_record h ok) rewardedCover depositOk
    have exitedCover := balanceChain_carry (fun _ _ ok =>
      coverage_fold_keeps (fun _ _ _ => coverage_voluntary)
        (by simpa only [← Array.foldlM_toList] using ok)) depositedCover exitOk
    have changedCover := balanceChain_carry (fun _ _ ok =>
      processBlsToExecutionChanges_step_of (fun a b => b.balances = a.balances) (fun _ => rfl)
        (fun one two => two.trans one) coverage_bls ok) exitedCover changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have depositsCover := balanceChain_carry (fun _ _ ok =>
        coverage_fold_keeps (action := fun a req => processDepositRequest a electra req)
          (fun _ _ _ action => balances_processDepositRequest action)
          (by simpa only [← Array.foldlM_toList] using ok)) changedCover depositRequestOk
      have withdrawalsCover := balanceChain_carry (fun _ _ ok =>
        coverage_fold_keeps (fun _ _ _ => coverage_withdrawal_request)
          (by simpa only [← Array.foldlM_toList] using ok)) depositsCover withdrawalOk
      have requestedCover := foldlM_ok_invariant (ReplayChain s)
        (fun _ _ _ h ok => balanceChain_record h ok) withdrawalsCover consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedCover := changedCover
    all_goals
      split at rest
      · exact balanceChain_record requestedCover rest
      · cases rest; exact requestedCover

/-- From Gloas, the replay of the payload of the parent extends a chain of events. -/
private theorem parentBalanceReplay_chain {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {start : BeaconState preset fork}
    {pre post : BalanceReplay preset fork} (initial : ReplayChain start pre)
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    ReplayChain start post := by
  unfold parentBalanceReplay at ok
  obtain ⟨parented, parentedOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · -- An empty parent keeps the state.
    rename_i empty
    cases ok
    rcases processParentExecutionPayload_ok parentedOk with ⟨-, -, rfl⟩ | ⟨full, -⟩
    · exact initial
    · exact absurd full empty
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  -- The builder payment, deposit and withdrawal requests keep the balances.
  have carriedCover := balanceChain_carry (fun a b action => by
    obtain ⟨settled, settledOk, action⟩ := bind_ok_iff.mp action
    obtain ⟨deposited, depositedOk, withdrawnOk⟩ := bind_ok_iff.mp action
    have settledSame : settled.balances = a.balances := by rw [settleParentPayment_eq settledOk]
    rw [coverage_fold_keeps (fun _ _ _ => coverage_withdrawal_request) withdrawnOk,
      coverage_fold_keeps (fun _ _ _ action => balances_processDepositRequest action)
        depositedOk, settledSame]) initial carriedOk
  have recordedCover := foldlM_ok_invariant (ReplayChain start)
    (fun _ _ _ h ok => balanceChain_record h ok) carriedCover recordedOk
  -- The requests of builders change only their registry.
  --
  -- The PQ registrations change only their records.
  --
  -- A voluntary exit request and the record keep the balances.
  refine balanceChain_carry (fun a b action => ?_) recordedCover last
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at action
  obtain ⟨deposited, depositedOk, exited, exitedOk, registered, registeredOk,
    requested, requestedOk, _, -, rfl⟩ := action
  have depositedSame := coverage_fold_keeps (fun _ _ _ action => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_eq action
    rfl) depositedOk
  have exitedSame := coverage_fold_keeps (fun _ _ _ action => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders action
    rfl) exitedOk
  have registeredSame : registered.balances = exited.balances := by
    obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq registeredOk
    rfl
  have requestedSame : requested.balances = registered.balances :=
    processParentVoluntaryExits_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun ok => by
        rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exitOk⟩
        · rfl
        · exact (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq exitOk).1)
      requestedOk
  exact requestedSame.trans
    (registeredSame.trans (exitedSame.trans depositedSame))

/-- From Gloas, the events of a block replay run in order from its start. -/
private theorem coverage_block_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : ReplayChain s post := by
  unfold gloasBlockBalanceReplay at ok
  obtain ⟨parented, parentedOk, ok⟩ := bind_ok_iff.mp ok
  have parentedCover := parentBalanceReplay_chain
    (BalanceChain.refl ⟨fork, s⟩ : ReplayChain s (s, [])) parentedOk
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have headedCover := balanceChain_carry (fun a b action => by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq action
    rfl) parentedCover headerOk
  obtain ⟨executed, executionOk, ok⟩ := bind_ok_iff.mp ok
  have executedCover := balanceChain_record headedCover executionOk
  obtain ⟨randao, randaoOk, ok⟩ := bind_ok_iff.mp ok
  have randaoCover := balanceChain_carry (fun a b action => by
    simp only [processRandao, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at action
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := action
    rfl) executedCover randaoOk
  obtain ⟨voted, votedOk, ok⟩ := bind_ok_iff.mp ok
  -- The vote on the deposit contract runs only before Heze, and keeps the balances.
  have votedCover : ReplayChain s voted := by
    split at votedOk
    · exact balanceChain_carry (fun a b action => by
        simp only [processEth1Data] at action
        split at action
        · obtain ⟨_, _, action⟩ := bind_ok_iff.mp action
          split at action <;> cases action <;> rfl
        · cases action) randaoCover votedOk
    · cases votedOk
      exact randaoCover
  obtain ⟨proposed, proposedOk, ok⟩ := bind_ok_iff.mp ok
  have proposedCover := foldlM_ok_invariant (ReplayChain s)
    (fun _ _ _ h ok => balanceChain_record h ok) votedCover proposedOk
  obtain ⟨slashed, slashedOk, ok⟩ := bind_ok_iff.mp ok
  have slashedCover := foldlM_ok_invariant (ReplayChain s)
    (fun _ _ _ h ok => balanceChain_record h ok) proposedCover slashedOk
  obtain ⟨attested, attestedOk, ok⟩ := bind_ok_iff.mp ok
  have attestedCover := foldlM_ok_invariant (ReplayChain s)
    (fun _ _ _ h ok => balanceChain_record h ok) slashedCover attestedOk
  obtain ⟨exited, exitOk, ok⟩ := bind_ok_iff.mp ok
  have exitedCover := balanceChain_carry (fun _ _ ok =>
    coverage_fold_keeps (fun _ _ _ => coverage_voluntary)
      (by simpa only [← Array.foldlM_toList] using ok)) attestedCover exitOk
  obtain ⟨changed, changedOk, ok⟩ := bind_ok_iff.mp ok
  have changedCover := balanceChain_carry (fun _ _ ok =>
    processBlsToExecutionChanges_step_of (fun a b => b.balances = a.balances) (fun _ => rfl)
      (fun one two => two.trans one) coverage_bls ok) exitedCover changedOk
  -- Payload attestations keep the state.
  obtain ⟨attestedPayload, payloadOk, ok⟩ := bind_ok_iff.mp ok
  have payloadCover := balanceChain_carry (fun _ _ ok =>
    coverage_fold_keeps (fun _ _ _ action => by
      obtain rfl := processPayloadAttestation_eq action
      rfl)
      (by simpa only [← Array.foldlM_toList] using ok)) changedCover payloadOk
  -- From PQ there is no sync aggregate, so the replay ends there.
  split at ok
  · exact balanceChain_record payloadCover ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact payloadCover

private theorem coverage_upgrade_kept {s : ForkedBeaconState preset}
    {next : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok next)
    (notElectra : s.fork ≠ .dencun) : BalanceChain s next.val [] := by
  have same (s t : ForkedBeaconState preset) (h : t.state.balances.data = s.state.balances.data) :
      BalanceChain s t [] := by
    intro i
    simp [actualBalanceAt, h]
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact same _ _ (upgradeToAltair_spec upgraded).2.1
  · subst ok; exact same _ _ rfl
  · subst ok; exact same _ _ rfl
  · subst ok; exact same _ _ rfl
  · exact False.elim (notElectra rfl)
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact same _ _ (upgradeToFulu_spec upgraded).2.1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact same _ _ (upgradeToGloas_spec upgraded).2.1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact same _ _ rfl
  -- The upgrade to PQ carries the balances as they are.
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    exact same _ _ rfl

private theorem coverage_upgrades {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : upgradeBalanceReplay (config := config) (checks := checks) s = .ok events) :
    BalanceChain s t events := by
  fun_induction processUpgrades config checks s generalizing t events with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    rw [upgradeBalanceReplay] at replayed
    simp only [due, ↓reduceIte, nextOk] at replayed
    dsimp only [bind, Except.bind] at replayed
    change (do
      let tail ← upgradeBalanceReplay (config := config) (checks := checks) next.val
      if s.fork = Fork.dencun then
        if electra : Fork.pectra ≤ next.val.fork then
          pure ((⟨.crossing, s, next.val, 0,
            ((next.val.state.pendingDeposits electra).data.toList.map
              fun (d : PendingDeposit) => d.amount.toNat).sum⟩ : BalanceEvent preset) :: tail)
        else pure tail
      else pure tail) = .ok events at replayed
    simp only [bind_ok_iff] at replayed
    obtain ⟨tail, tailOk, last⟩ := replayed
    have covered := ih next rest tailOk
    by_cases crossing : s.fork = .dencun
    · obtain ⟨fork, state⟩ := s
      dsimp only at crossing
      subst fork
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨after, upgraded, rfl⟩ := nextOk
      simp only [↓reduceIte, show Fork.pectra ≤ .pectra from Nat.le_refl _, ↓reduceDIte,
        pure, Except.pure, Except.ok.injEq] at last
      subst events
      exact balanceChain_append (balanceChain_event
        ⟨.crossing, ⟨.dencun, state⟩, ⟨.pectra, after⟩, 0,
          ((after.pendingDeposits (by decide)).data.toList.map
            fun d => d.amount.toNat).sum⟩) covered
    · simp only [crossing, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at last
      subst events
      simpa only [List.nil_append] using balanceChain_append
        (coverage_upgrade_kept nextOk crossing) covered
  | case2 s due =>
    cases ok
    rw [upgradeBalanceReplay] at replayed
    simp [due, pure, Except.pure] at replayed
    subst events
    exact .refl _

def coveragePath (debit : Bool) (i : Nat) (path : List (ForkedBeaconState preset)) : Nat :=
  if debit then pathDebits i path else pathCredits i path

/-- Every event of the upgrade replay is a fork crossing. -/
theorem upgradeBalanceReplay_crossing {s : ForkedBeaconState preset}
    {events : List (BalanceEvent preset)}
    (ok : upgradeBalanceReplay (config := config) (checks := checks) s = .ok events) :
    ∀ e ∈ events, e.source = .crossing := by
  fun_induction upgradeBalanceReplay (config := config) (checks := checks) s
    generalizing events with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨prior, priorOk, last⟩ := bind_ok_iff.mp rest
    have crossing := ih next priorOk
    repeat' split at last
    all_goals
      cases last
      first
        | exact crossing
        | intro e mem
          rcases List.mem_cons.mp mem with rfl | mem
          · rfl
          · exact crossing e mem
  | case2 =>
    cases ok
    exact fun _ mem => by cases mem

private theorem step_balanceChain {x y : ForkedBeaconState preset}
    (step : Step config checks x y)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    ∃ p first second, (step.balancePath = [x, y] ∧ p = x ∨ step.balancePath = [x, p, y]) ∧
      events = first ++ second ∧ BalanceChain x p first ∧ BalanceChain p y second ∧
      (step.balancePath = [x, p, y] → ∀ e ∈ second, e.source = .crossing) := by
  cases step with
  | @block fork _ _ engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    by_cases before : fork < .glamsterdam
    · obtain ⟨recorded, replay⟩ := blockBalanceReplay_result _ _ before engine signed.message
        run.processedOk
      simp only [Step.balanceEvents, before, ↓reduceDIte, replay, bind, Except.bind,
        pure, Except.pure, Except.ok.injEq] at replayed
      subst events
      exact ⟨_, [], _, .inl ⟨rfl, rfl⟩, rfl, .refl _,
        coverage_block before engine signed.message replay, by simp [Step.balancePath]⟩
    -- From Gloas the block replays its parent payload first.
    · have gloas := Nat.le_of_not_lt before
      obtain ⟨recorded, replay⟩ := gloasBlockBalanceReplay_result _ _ gloas engine
        signed.message run.processedOk
      simp only [Step.balanceEvents, before, ↓reduceDIte, replay, bind, Except.bind,
        pure, Except.pure, Except.ok.injEq] at replayed
      subst events
      exact ⟨_, [], _, .inl ⟨rfl, rfl⟩, rfl, .refl _,
        coverage_block_gloas gloas engine signed.message replay, by simp [Step.balancePath]⟩
  | slot ok =>
    obtain ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk, split⟩ :=
      Step.balanceEvents_slot_any_fork ok replayed
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    have path : (Step.slot ok).balancePath = [x, ⟨x.fork, advanced⟩, y] := by
      simp [Step.balancePath, advanceOk, Except.toOption]
    have crossed := coverage_upgrades upgrades crossingOk
    rcases split with ⟨kept, rfl⟩ |
      ⟨middle, -, -, recorded, recordOk, -, -, -, -, -, -, balances, rfl, -⟩
    · exact ⟨_, [], _, .inr path, rfl, balanceChain_same (by rw [kept, cachedEq]),
        crossed, fun _ => upgradeBalanceReplay_crossing crossingOk⟩
    -- The builder payments after the replay keep the balances.
    · have cachedChain : BalanceChain x ⟨x.fork, cached⟩ [] :=
        balanceChain_same (by rw [cachedEq])
      refine ⟨_, recorded, crossings, .inr path, rfl, ?_, crossed,
        fun _ => upgradeBalanceReplay_crossing crossingOk⟩
      simpa only [List.nil_append, List.append_nil] using
        balanceChain_append (balanceChain_append cachedChain (coverage_epoch recordOk))
          (balanceChain_same balances)

/-- A chain of events, in terms of its ends and of each pair of consecutive events. -/
private theorem BalanceChain.plain :
    ∀ {x y : ForkedBeaconState preset} {events : List (BalanceEvent preset)},
    BalanceChain x y events →
      (events = [] → ∀ i, actualBalanceAt y i = actualBalanceAt x i) ∧
      (∀ e ∈ events.head?, ∀ i, actualBalanceAt e.before i = actualBalanceAt x i) ∧
      (∀ e ∈ events.getLast?, ∀ i, actualBalanceAt e.after i = actualBalanceAt y i) ∧
      events.IsChain (fun e e' => ∀ i, actualBalanceAt e.after i = actualBalanceAt e'.before i)
  | _, _, [], chain => ⟨fun _ => chain, by simp, by simp, .nil⟩
  | _, _, [e], chain => ⟨nofun, by simpa using chain.1, by simpa using fun i => (chain.2 i).symm,
      .singleton e⟩
  | _, _, e :: e' :: rest, chain => by
    obtain ⟨_, head, last, linked⟩ := BalanceChain.plain chain.2
    refine ⟨nofun, by simpa using chain.1, by simpa using last, ?_⟩
    exact .cons_cons (fun i => (head e' (by simp) i).symm) linked

/-- The events of a step in order, around the state at which effective balances update. -/
theorem _root_.EthLib.Consensus.Step.balanceChain {x y : ForkedBeaconState preset}
    -- A step of the chain takes `x` to `y`.
    (step : Step config checks x y)
    {events : List (BalanceEvent preset)}
    -- The step records the events `events`.
    (replayed : step.balanceEvents = .ok events) :
    -- There are a middle state `p` and two parts `first` and `second` of the events.
    ∃ p first second,
      -- A block goes from `x` to `y` with `p = x`; a slot passes `p`, its state before upgrades.
      (step.balancePath = [x, y] ∧ p = x ∨ step.balancePath = [x, p, y]) ∧
      -- The events are those of `first`, then those of `second`.
      events = first ++ second ∧
      -- With no event in `first`, `p` has the balances of `x`.
      (first = [] → ∀ i, actualBalanceAt p i = actualBalanceAt x i) ∧
      -- The first event of `first` starts at the balances of `x`.
      (∀ e ∈ first.head?, ∀ i, actualBalanceAt e.before i = actualBalanceAt x i) ∧
      -- The last event of `first` ends at the balances of `p`.
      (∀ e ∈ first.getLast?, ∀ i, actualBalanceAt e.after i = actualBalanceAt p i) ∧
      -- Each event of `first` starts at the balances where the one before it ends.
      first.IsChain (fun e e' => ∀ i, actualBalanceAt e.after i = actualBalanceAt e'.before i) ∧
      -- With no event in `second`, `y` has the balances of `p`.
      (second = [] → ∀ i, actualBalanceAt y i = actualBalanceAt p i) ∧
      -- The first event of `second` starts at the balances of `p`.
      (∀ e ∈ second.head?, ∀ i, actualBalanceAt e.before i = actualBalanceAt p i) ∧
      -- The last event of `second` ends at the balances of `y`.
      (∀ e ∈ second.getLast?, ∀ i, actualBalanceAt e.after i = actualBalanceAt y i) ∧
      -- Each event of `second` starts at the balances where the one before it ends.
      second.IsChain (fun e e' => ∀ i, actualBalanceAt e.after i = actualBalanceAt e'.before i) ∧
      -- When the path passes through `p`, every event of `second` is a fork upgrade crossing.
      (step.balancePath = [x, p, y] → ∀ e ∈ second, e.source = .crossing) :=
  let ⟨p, first, second, path, split, one, two, crossings⟩ := step_balanceChain step replayed
  ⟨p, first, second, path, split, one.plain.1, one.plain.2.1, one.plain.2.2.1,
    one.plain.2.2.2, two.plain.1, two.plain.2.1, two.plain.2.2.1, two.plain.2.2.2, crossings⟩

/-- The events of a replay cover the balance changes from its start. -/
private theorem coverage_step {x y : ForkedBeaconState preset} (step : Step config checks x y)
    {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) :
    ∀ debit i, coveragePath debit i step.balancePath ≤
      (events.map fun e => coverageDelta debit e.before e.after i).sum := by
  obtain ⟨p, first, second, path, rfl, one, two, _⟩ := step_balanceChain step replayed
  intro debit i
  rw [List.map_append, List.sum_append]
  rcases path with ⟨path, rfl⟩ | path <;> rw [path]
  · have both := (balanceChain_append one two).coverage debit i
    rw [List.map_append, List.sum_append] at both
    cases debit <;> simpa [coveragePath, pathCredits, pathDebits, coverageDelta] using both
  · have both := Nat.add_le_add (one.coverage debit i) (two.coverage debit i)
    cases debit <;> simpa [coveragePath, pathCredits, pathDebits, coverageDelta] using both

private theorem coverage_path_append (debit : Bool) (i : Nat)
    (a b : List (ForkedBeaconState preset)) (x : ForkedBeaconState preset) :
    coveragePath debit i (a ++ x :: b) =
      coveragePath debit i (a ++ [x]) + coveragePath debit i (x :: b) := by
  cases debit <;> simp only [coveragePath, ↓reduceIte]
  all_goals
    induction a with
    | nil => simp [pathCredits, pathDebits]
    | cons first rest ih =>
      cases rest with
      | nil => simp [pathCredits, pathDebits]
      | cons second rest => simpa [pathCredits, pathDebits, Nat.add_assoc] using ih

theorem coverage_run {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events) :
    ∀ debit i, coveragePath debit i run.balancePath ≤
      (events.map fun e => coverageDelta debit e.before e.after i).sum := by
  induction run generalizing events with
  | nil =>
    cases replayed
    intro debit i
    cases debit <;> simp [coveragePath, Run.balancePath, pathCredits, pathDebits]
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    have priorCover := ih selected priorOk
    have addedCover := coverage_step step addedOk
    obtain ⟨initialPath, prefixEq⟩ := Run.balancePath_last pre
    have stepStarts : ∃ rest, step.balancePath = middle :: rest :=
      List.head?_eq_some_iff.mp (Step.balancePath_ends step).1
    obtain ⟨suffix, suffixEq⟩ := stepStarts
    intro debit i
    have splitPath : coveragePath debit i (pre.snoc step).balancePath =
        coveragePath debit i pre.balancePath + coveragePath debit i step.balancePath := by
      rw [Run.balancePath, suffixEq, coverage_path_append]
      congr 1
      rw [prefixEq]
      rw [List.append_assoc]
      change coveragePath debit i (initialPath ++ middle :: [middle]) = _
      rw [coverage_path_append]
      cases debit <;> simp [coveragePath, pathCredits, pathDebits]
    rw [splitPath, List.map_append, List.sum_append]
    exact Nat.add_le_add (priorCover debit i) (addedCover debit i)

/-- The largest fall of a balance below its start, over the prefixes of a list of events.

Each event falls by its debit and rises by its credit; a credit offsets only later debits. -/
def runningDrop (debit credit : BalanceEvent preset → Nat) : List (BalanceEvent preset) → Nat
  | [] => 0
  | event :: rest => runningDrop debit credit rest + debit event - credit event

/-- The running drop grows with the debits and shrinks with the credits. -/
theorem runningDrop_mono {debit credit debit' credit' : BalanceEvent preset → Nat}
    {events : List (BalanceEvent preset)}
    (each : ∀ e ∈ events, debit e ≤ debit' e ∧ credit' e ≤ credit e) :
    runningDrop debit credit events ≤ runningDrop debit' credit' events := by
  induction events with
  | nil => exact Nat.le_refl _
  | cons event rest ih =>
    have later := ih fun e member => each e (List.mem_cons_of_mem _ member)
    have first := each event List.mem_cons_self
    simp only [runningDrop]
    omega

/-- The running drop of a prefix is at most that of the whole list. -/
theorem runningDrop_le_append (debit credit : BalanceEvent preset → Nat)
    (first second : List (BalanceEvent preset)) :
    runningDrop debit credit first ≤ runningDrop debit credit (first ++ second) := by
  induction first with
  | nil => exact Nat.zero_le _
  | cons event rest ih =>
    simp only [List.cons_append, runningDrop]
    omega

/-- The running drop of validator `i`, from the balance changes that the events record. -/
abbrev balanceDrop (i : Nat) : List (BalanceEvent preset) → Nat :=
  runningDrop (fun e => coverageDelta true e.before e.after i)
    (fun e => coverageDelta false e.before e.after i)

/-- Events in order from `x` to `y`, then any events: the drop from `x` covers the fall to `y`. -/
private theorem BalanceChain.drop {x y : ForkedBeaconState preset}
    {first : List (BalanceEvent preset)} (chain : BalanceChain x y first)
    (second : List (BalanceEvent preset)) (i : Nat) :
    actualBalanceAt x i + balanceDrop i second ≤
      actualBalanceAt y i + balanceDrop i (first ++ second) := by
  induction first generalizing x with
  | nil =>
    have same : actualBalanceAt y i = actualBalanceAt x i := chain i
    simp only [List.nil_append]
    omega
  | cons event rest ih =>
    have start := chain.1 i
    have later := ih chain.2
    simp only [List.cons_append, balanceDrop, runningDrop, coverageDelta, ↓reduceIte,
      Bool.false_eq_true] at later ⊢
    omega

/-- The running rise of validator `i`, from the balance changes that the events record. -/
abbrev balanceRise (i : Nat) : List (BalanceEvent preset) → Nat :=
  runningDrop (fun e => coverageDelta false e.before e.after i)
    (fun e => coverageDelta true e.before e.after i)

/-- Events in order from `x` to `y`, then any events: the rise from `x` covers the gain to `y`. -/
private theorem BalanceChain.rise {x y : ForkedBeaconState preset}
    {first : List (BalanceEvent preset)} (chain : BalanceChain x y first)
    (second : List (BalanceEvent preset)) (i : Nat) :
    actualBalanceAt y i + balanceRise i second ≤
      actualBalanceAt x i + balanceRise i (first ++ second) := by
  induction first generalizing x with
  | nil =>
    have same : actualBalanceAt y i = actualBalanceAt x i := chain i
    simp only [List.nil_append]
    omega
  | cons event rest ih =>
    have start := chain.1 i
    have later := ih chain.2
    simp only [List.cons_append, balanceRise, runningDrop, coverageDelta, ↓reduceIte,
      Bool.false_eq_true] at later ⊢
    omega

private theorem run_balanceChain_prefixes {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events) :
    BalanceChain x y events ∧ ∀ p ∈ run.balancePath, ∃ first second,
      events = first ++ second ∧ BalanceChain x p first := by
  induction run generalizing events with
  | nil =>
    cases replayed
    refine ⟨.refl _, fun p member => ⟨[], [], rfl, ?_⟩⟩
    simp only [Run.balancePath, List.mem_singleton] at member
    subst p
    exact .refl _
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    obtain ⟨whole, prefixes⟩ := ih selected priorOk
    obtain ⟨p, first, second, path, rfl, one, two, _⟩ := step_balanceChain step addedOk
    have toMid := balanceChain_append whole one
    refine ⟨by simpa only [List.append_assoc] using balanceChain_append toMid two, ?_⟩
    intro q member
    simp only [Run.balancePath, List.mem_append] at member
    rcases member with member | member
    · obtain ⟨a, b, split, chain⟩ := prefixes q member
      exact ⟨a, b ++ (first ++ second), by rw [split, List.append_assoc], chain⟩
    · have atMiddle : ∃ a b, prior ++ (first ++ second) = a ++ b ∧ BalanceChain x middle a :=
        ⟨prior, first ++ second, rfl, whole⟩
      have atP : ∃ a b, prior ++ (first ++ second) = a ++ b ∧ BalanceChain x p a :=
        ⟨prior ++ first, second, by rw [List.append_assoc], toMid⟩
      have atLast : ∃ a b, prior ++ (first ++ second) = a ++ b ∧ BalanceChain x last a :=
        ⟨prior ++ (first ++ second), [], by rw [List.append_nil],
          by simpa only [List.append_assoc] using balanceChain_append toMid two⟩
      rcases path with ⟨path, rfl⟩ | path <;> rw [path] at member <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      · rcases member with rfl | rfl
        · exact atMiddle
        · exact atLast
      · rcases member with rfl | rfl | rfl
        · exact atMiddle
        · exact atP
        · exact atLast

/-- At each state that an update of the effective balances reads, the balance is within the drop.

That is, it has fallen from its value at `x` by at most the running drop of the events. -/
theorem balance_le_add_balanceDrop {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) :
    ∀ p ∈ run.balancePath, actualBalanceAt x i ≤ actualBalanceAt p i + balanceDrop i events := by
  intro p member
  obtain ⟨first, second, split, chain⟩ :=
    (run_balanceChain_prefixes run high endEpoch replayed).2 p member
  have bound := chain.drop second i
  rw [← split] at bound
  omega

/-- At each state that an update of the effective balances reads, the balance is within the rise.

That is, it has grown from its value at `x` by at most the running rise of the events. -/
theorem balance_le_add_balanceRise {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) :
    ∀ p ∈ run.balancePath, actualBalanceAt p i ≤ actualBalanceAt x i + balanceRise i events := by
  intro p member
  obtain ⟨first, second, split, chain⟩ :=
    (run_balanceChain_prefixes run high endEpoch replayed).2 p member
  have bound := chain.rise second i
  rw [← split] at bound
  omega

/-- The coverage of one event, summed over validators, is at most its credits or debits. -/
theorem coverage_event_sum (event : BalanceEvent preset) (n : Nat) (debit : Bool) :
    (∑ i ∈ Finset.range n, coverageDelta debit event.before event.after i) ≤
      if debit then event.debits else event.credits := by
  have bound (a b : ForkedBeaconState preset) :
      (∑ i ∈ Finset.range n, (actualBalanceAt a i - actualBalanceAt b i)) ≤
        ∑ i ∈ Finset.range a.state.balances.data.size,
          (actualBalanceAt a i - actualBalanceAt b i) := by
    by_cases small : n ≤ a.state.balances.data.size
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono small) (by intros; omega)
    · have le : a.state.balances.data.size ≤ n := by omega
      apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono le)
      intro i _ outside
      have ge : a.state.balances.data.size ≤ i := by simpa using outside
      simp [actualBalanceAt, Array.getElem?_eq_none (by omega)]
  cases debit <;> exact bound _ _

/-- The coverage of a list of events, summed over validators, is at most its totals. -/
theorem coverage_sum_events (events : List (BalanceEvent preset)) (n : Nat) (debit : Bool) :
    (∑ i ∈ Finset.range n,
      (events.map fun e => coverageDelta debit e.before e.after i).sum) ≤
      (events.map fun e => if debit then e.debits else e.credits).sum := by
  induction events with
  | nil => simp
  | cons event rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    exact Nat.add_le_add (coverage_event_sum event n debit) ih

def queueCarry (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  if electra : .pectra ≤ x.fork then
    (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
      (x.state.exitBalanceToConsume electra).toNat else 0) +
    (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
      (x.state.consolidationBalanceToConsume electra).toNat else 0)
  else 0

def initialExcess (x : ForkedBeaconState preset) : Nat :=
  ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
    actualBalanceAt x i.toNat - effectiveAt x i.toNat).sum

/-- Count future activations and previous-epoch voters, not validators that exited long ago. -/
def activationCarry (x : ForkedBeaconState preset) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
    if isActiveValidator v (getCurrentEpoch x.state) then 0
    else if isActiveValidator v (getPreviousEpoch x.state) ||
        getCurrentEpoch x.state < v.activationEpoch then max (effectiveAt x i) (actualBalanceAt x i)
    else 0).sum

def scheduledExitCarry (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  (x.state.validators.data.toList.filter fun v =>
    isActiveValidator v (getCurrentEpoch x.state) && v.exitEpoch != FAR_FUTURE_EPOCH &&
      v.exitEpoch.toNat ≤ high + 1).foldl
      (fun total v => total + v.effectiveBalance.toNat) 0

/-- A bound on the consolidation churn before Gloas, for an active balance of at most `stake`.

It skips the rounding to an increment, so it is at least the churn that the transition computes. -/
def consolidationRate (stake : Nat) : Nat :=
  max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat stake / config.CHURN_LIMIT_QUOTIENT.toNat) -
      config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- The number of epochs from the current epoch of `x` to `high + 1`, both included. -/
def driftHorizon (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  high + 2 - (getCurrentEpoch x.state).toNat

/-- New registry entries come from block deposits or the bounded pending-deposit pass. -/
def registryWindow (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  x.state.validators.data.size + driftHorizon x high *
    (preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)

/-- Electra deposit churn includes active top-ups, but not credits to already withdrawn keys. -/
def depositWindow (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat else 0) +
    driftHorizon x high * config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- Funding that can still support active stake, including queued consolidation sources.

A validator still to activate counts only while its exit is ahead too.

From PQ a validator can exit before it activates, and it is then never active.

The maximum retains effective stake above actual balance without counting all registry entries. -/
def fundedStake (x : ForkedBeaconState preset) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
    let pending := if electra : .pectra ≤ x.fork then
      (x.state.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)
      else false
    if isActiveValidator v (getCurrentEpoch x.state) ||
        (getCurrentEpoch x.state < v.activationEpoch && getCurrentEpoch x.state < v.exitEpoch) ||
          pending then
      max (effectiveAt x i) (actualBalanceAt x i)
    else 0).sum

/-- Consolidation credits whose source has already withdrawn stay explicit in the bound.

They do not consume deposit churn. -/
def withdrawnConsolidationCredit (event : BalanceEvent preset) : Nat :=
  if electra : .pectra ≤ event.before.fork then
    (event.before.state.validators.data.toList.zipIdx.map fun (v, i) =>
      if v.withdrawableEpoch.toNat ≤ (getCurrentEpoch event.before.state).toNat &&
          (event.before.state.pendingConsolidations electra).data.any
            (fun c => c.sourceIndex.toNat == i) then
        actualBalanceAt event.after i - actualBalanceAt event.before i
      else 0).sum
  else 0

/-- Consolidations move existing funding; deposits have churn and a withdrawn-source exception.

Before Electra a deposit credits its balance at once, with no churn, so it is a credit. -/
def fundingCredit (event : BalanceEvent preset) : Nat :=
  match event.source with
  | .consolidations => 0
  | .deposits =>
    if .pectra ≤ event.before.fork then withdrawnConsolidationCredit event
    else event.creditLimit
  | _ => event.creditLimit

/-- Active stake is funded initially, by deposit churn, or by non-transfer credits.

With a withdrawal delay below two epochs, it is the registry window times the largest balance. -/
def activeStakeWindow (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  if 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat then
    fundedStake x + depositWindow (config := config) x high + (events.map fundingCredit).sum
  else registryWindow x high * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-- A sum over the indexed registry is a sum over the index range. -/
theorem funding_sum_zipIdx (vs : List Validator) (f : Validator → Nat → Nat) :
    (vs.zipIdx.map fun (v, i) => f v i).sum =
      ∑ i ∈ Finset.range vs.length, (vs[i]?.map (fun v => f v i)).getD 0 := by
  let weight := fun i => (vs[i]?.map (fun v => f v i)).getD 0
  have same : vs.zipIdx.map (fun (v, i) => f v i) =
      (vs.zipIdx.map Prod.snd).map weight := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨v, i⟩ member
    have found := List.mem_zipIdx_iff_getElem?.mp member
    simp [weight, found]
  rw [same, List.zipIdx_map_snd]
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range,
    Multiset.map_coe, Multiset.sum_coe, List.range_eq_range']

/-- The active stake of a state is at most its funded stake.

The keys of the registry must be distinct, so each active key weighs its own validator.

Each position of the registry must fit 64 bits.

That validator is active, and the funded stake counts it at its effective balance or more. -/
theorem funding_active_le (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable) (unique : PubkeysDistinct x.state) :
    Models.stake (effectiveWeight x.state) (activeKeys x.state) ≤ fundedStake x := by
  have foundActive {i : ValidatorIndex}
      (member : i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state)) :=
    (mem_getActiveValidatorIndices_of_indexable indexable).mp member
  have inside : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      i.toNat < x.state.validators.data.size := by
    intro i member
    obtain ⟨v, found, _⟩ := foundActive member
    exact (Array.getElem?_eq_some_iff.mp found).1
  rw [activeKeys, keys_weight _ _ unique inside]
  unfold fundedStake
  rw [funding_sum_zipIdx x.state.validators.data.toList (fun v i =>
    if isActiveValidator v (getCurrentEpoch x.state) ||
        (decide (getCurrentEpoch x.state < v.activationEpoch) &&
          decide (getCurrentEpoch x.state < v.exitEpoch)) ||
        (if electra : .pectra ≤ x.fork then
          (x.state.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)
          else false) then max (effectiveAt x i) (actualBalanceAt x i) else 0)]
  simp only [Array.length_toList, Array.getElem?_toList]
  apply Finset.sum_le_sum_of_injOn (fun i => i.toNat)
  · intro i _ j _ eq
    exact UInt64.toNat_inj.mp eq
  · intro i member
    obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_range.mpr (inside j (List.mem_toFinset.mp chosen))
  · intro i member
    obtain ⟨v, found, active⟩ := foundActive (List.mem_toFinset.mp member)
    simp only [found, Option.map_some, Option.getD_some, active, Bool.true_or, ↓reduceIte]
    exact (by simp [effectiveAt, found] : v.effectiveBalance.toNat ≤
      max (effectiveAt x i.toNat) (actualBalanceAt x i.toNat))
  · intro _ _ _
    exact Nat.zero_le _

private theorem funding_lifecycle_loose {v w : Validator} {before after : Epoch}
    (life : ValidatorLifecycle v w) (epochs : before.toNat ≤ after.toNat)
    (active : isActiveValidator w after = true ∨ after < w.activationEpoch) :
    isActiveValidator v before = true ∨ before < v.activationEpoch := by
  have farValue : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 18446744073709551615 := rfl
  by_cases future : before < v.activationEpoch
  · exact Or.inr future
  have activation : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    have maxEpoch : after.toNat ≤ FAR_FUTURE_EPOCH.toNat := by
      have := after.toNat_lt
      simp only [FAR_FUTURE_EPOCH]
      omega
    have old : before = FAR_FUTURE_EPOCH := by
      apply UInt64.toNat_inj.mp
      have bound := before.toNat_lt
      rw [UInt64.lt_iff_toNat_lt, far] at future
      simp only [FAR_FUTURE_EPOCH] at *
      omega
    have later : after = FAR_FUTURE_EPOCH := by
      apply UInt64.toNat_inj.mp
      rw [old] at epochs
      omega
    rcases active with active | active
    · have bound := w.exitEpoch.toNat_lt
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt, later, FAR_FUTURE_EPOCH] at active
      omega
    · have bound := w.activationEpoch.toNat_lt
      rw [UInt64.lt_iff_toNat_lt, later] at active
      simp only [FAR_FUTURE_EPOCH] at active
      omega
  have sameActivation := life.activationEpoch activation
  have oldActivation : v.activationEpoch ≤ before := UInt64.not_lt.mp future
  rcases active with active | futureAfter
  · have bounds : w.activationEpoch ≤ after ∧ after < w.exitEpoch := by
      simpa only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] using active
    have exits := bounds.2
    have exit : before < v.exitEpoch := by
      by_cases assigned : v.exitEpoch = FAR_FUTURE_EPOCH
      · have beyond := UInt64.lt_iff_toNat_lt.mp exits
        have bound := w.exitEpoch.toNat_lt
        rw [UInt64.lt_iff_toNat_lt, assigned]
        simp only [FAR_FUTURE_EPOCH]
        omega
      · rw [life.exitEpoch assigned] at exits
        exact UInt64.lt_iff_toNat_lt.mpr (lt_of_le_of_lt epochs
          (UInt64.lt_iff_toNat_lt.mp exits))
    exact Or.inl (by simp [isActiveValidator, oldActivation, exit])
  · rw [sameActivation, UInt64.lt_iff_toNat_lt] at futureAfter
    have old := UInt64.le_iff_toNat_le.mp oldActivation
    omega

/-- Lifecycle preservation carries active-or-waiting support back to an earlier epoch.

A validator waits when both its activation and its exit are ahead. -/
theorem funding_lifecycle_support {v w : Validator} {before after : Epoch}
    (life : ValidatorLifecycle v w) (epochs : before.toNat ≤ after.toNat)
    (active : isActiveValidator w after = true ∨
      (after < w.activationEpoch ∧ after < w.exitEpoch)) :
    isActiveValidator v before = true ∨
      (before < v.activationEpoch ∧ before < v.exitEpoch) := by
  -- The later exit is ahead, and an exit stays once it is set, so the earlier one is ahead too.
  have exits : after < w.exitEpoch := by
    rcases active with active | waits
    · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      exact active.2
    · exact waits.2
  have exit : before < v.exitEpoch := by
    by_cases assigned : v.exitEpoch = FAR_FUTURE_EPOCH
    · have beyond := UInt64.lt_iff_toNat_lt.mp exits
      have bound := w.exitEpoch.toNat_lt
      have farValue : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
      rw [UInt64.lt_iff_toNat_lt, assigned]
      omega
    · rw [life.exitEpoch assigned] at exits
      exact UInt64.lt_iff_toNat_lt.mpr (lt_of_le_of_lt epochs (UInt64.lt_iff_toNat_lt.mp exits))
  exact (funding_lifecycle_loose life epochs (active.imp_right And.left)).imp_right
    fun future => ⟨future, exit⟩

private theorem funding_source_inactive (v : Validator) (current next : Epoch)
    (nextEq : next.toNat = current.toNat + 1)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ordered : v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      v.withdrawableEpoch.toNat)
    (eligible : v.withdrawableEpoch ≤ next) : isActiveValidator v current = false := by
  have withdrawable := UInt64.le_iff_toNat_le.mp eligible
  have exited : v.exitEpoch ≤ current := UInt64.le_iff_toNat_le.mpr (by omega)
  simp [isActiveValidator, UInt64.not_lt.mpr exited]

/-- The funded stake with an explicit queue of pending consolidations.

During the pass, only the unprocessed suffix supplies pending-source support. -/
def fundingPotential {fork : Fork} (s : BeaconState preset fork)
    (queue : List PendingConsolidation) : Nat :=
  ∑ i ∈ Finset.range s.validators.data.size,
    (s.validators.data[i]?.map fun v =>
      if isActiveValidator v (getCurrentEpoch s) ||
          (decide (getCurrentEpoch s < v.activationEpoch) &&
            decide (getCurrentEpoch s < v.exitEpoch)) ||
          queue.any (fun c => c.sourceIndex.toNat == i) then
        max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i)
      else 0).getD 0

/-- The funded stake that also counts a validator whose exit has passed before its activation.

From genesis to a state before PQ, no validator exits before it activates, so both agree. -/
def fundedStakeWithStranded (x : ForkedBeaconState preset) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
    let pending := if electra : .pectra ≤ x.fork then
      (x.state.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)
      else false
    if isActiveValidator v (getCurrentEpoch x.state) ||
        getCurrentEpoch x.state < v.activationEpoch || pending then
      max (effectiveAt x i) (actualBalanceAt x i)
    else 0).sum

/-- The potential that also counts a validator whose exit has passed before its activation.

From genesis to a state before PQ, no validator exits before it activates, so both agree. -/
def fundingPotentialWithStranded {fork : Fork} (s : BeaconState preset fork)
    (queue : List PendingConsolidation) : Nat :=
  ∑ i ∈ Finset.range s.validators.data.size,
    (s.validators.data[i]?.map fun v =>
      if isActiveValidator v (getCurrentEpoch s) ||
          decide (getCurrentEpoch s < v.activationEpoch) ||
          queue.any (fun c => c.sourceIndex.toNat == i) then
        max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i)
      else 0).getD 0

/-- When every validator activates no later than it exits, the funded stake counts the same keys.

A validator whose activation is ahead then also has its exit ahead. -/
theorem fundedStake_eq_withStranded (x : ForkedBeaconState preset)
    (order : ActivationExitOrder x.state) : fundedStake x = fundedStakeWithStranded x := by
  unfold fundedStake fundedStakeWithStranded
  congr 1
  apply List.map_congr_left
  intro p member
  obtain ⟨v, i⟩ := p
  have held : v ∈ x.state.validators.data :=
    Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp member))
  by_cases ahead : getCurrentEpoch x.state < v.activationEpoch
  · simp [ahead, UInt64.lt_of_lt_of_le ahead (order v held)]
  · simp [ahead]

/-- When every validator activates no later than it exits, the potential counts the same keys. -/
theorem fundingPotential_eq_withStranded {fork : Fork} (s : BeaconState preset fork)
    (queue : List PendingConsolidation) (order : ActivationExitOrder s) :
    fundingPotential s queue = fundingPotentialWithStranded s queue := by
  unfold fundingPotential fundingPotentialWithStranded
  apply Finset.sum_congr rfl
  intro i _
  cases found : s.validators.data[i]? with
  | none => rfl
  | some v =>
    have held := Array.mem_of_getElem? found
    by_cases ahead : getCurrentEpoch s < v.activationEpoch
    · simp [ahead, UInt64.lt_of_lt_of_le ahead (order v held)]
    · simp [ahead]

/-- From genesis to a state before PQ, the funded stake equals the count with stranded keys. -/
theorem _root_.EthLib.Consensus.Run.fundedStake_eq_withStranded
    {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (early : x.fork < .pq) : fundedStake x = fundedStakeWithStranded x :=
  DirectSafety.fundedStake_eq_withStranded x (run.activationExitOrder genesis early)

/-- From genesis to a state before PQ, the potential equals the count with stranded keys. -/
theorem _root_.EthLib.Consensus.Run.fundingPotential_eq_withStranded
    {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (early : x.fork < .pq) (queue : List PendingConsolidation) :
    fundingPotential x.state queue = fundingPotentialWithStranded x.state queue :=
  DirectSafety.fundingPotential_eq_withStranded x.state queue
    (run.activationExitOrder genesis early)

/-- With the state's own queue, the potential is the funded stake. -/
theorem fundingPotential_eq {fork : Fork} (s : BeaconState preset fork) :
    fundingPotential s (fundingSources s) = fundedStake ⟨fork, s⟩ := by
  unfold fundedStake fundingSources
  rw [funding_sum_zipIdx s.validators.data.toList (fun v i =>
    if isActiveValidator v (getCurrentEpoch s) ||
        (decide (getCurrentEpoch s < v.activationEpoch) &&
          decide (getCurrentEpoch s < v.exitEpoch)) ||
        (if electra : .pectra ≤ fork then
          (s.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)
          else false)
      then max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) else 0)]
  by_cases electra : .pectra ≤ fork
  · simp only [fundingPotential, electra, ↓reduceDIte, Array.length_toList,
      Array.getElem?_toList, Array.any_toList]
  · simp [fundingPotential, electra]

/-- Adding pending-consolidation supports cannot lower the funding potential. -/
theorem fundingPotential_mono {fork : Fork} (s : BeaconState preset fork)
    {one two : List PendingConsolidation} (included : ∀ c ∈ one, c ∈ two) :
    fundingPotential s one ≤ fundingPotential s two := by
  apply Finset.sum_le_sum
  intro i _
  cases found : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    have pending : one.any (fun c => c.sourceIndex.toNat == i) = true →
        two.any (fun c => c.sourceIndex.toNat == i) = true := by
      intro present
      obtain ⟨c, member, eq⟩ := List.any_eq_true.mp present
      exact List.any_eq_true.mpr ⟨c, included c member, eq⟩
    cases active : isActiveValidator v (getCurrentEpoch s) <;>
      cases future : decide (getCurrentEpoch s < v.activationEpoch) <;>
      cases waits : decide (getCurrentEpoch s < v.exitEpoch) <;>
      cases queued : one.any (fun c => c.sourceIndex.toNat == i) <;>
      simp_all

/-- A step keeping the registry size and lifecycles raises the potential by at most its credits. -/
theorem fundingPotential_change {fork : Fork} {s t : BeaconState preset fork}
    -- The queues after and before the step, and a credit for each registry position.
    (queue beforeQueue : List PendingConsolidation) (credits : Nat → Nat)
    -- The step keeps the size of the registry.
    (size : t.validators.data.size = s.validators.data.size)
    -- Each validator of `s` goes on in `t` along its lifecycle.
    (life : RegistryLifecycle s t)
    -- The current epoch does not decrease.
    (epochs : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    -- Each source in `queue` is in `beforeQueue`, or at `s` it is active or not yet activated.
    (pending : ∀ i, queue.any (fun c => c.sourceIndex.toNat == i) = true →
      beforeQueue.any (fun c => c.sourceIndex.toNat == i) = true ∨
        ∃ v, s.validators.data[i]? = some v ∧
          (isActiveValidator v (getCurrentEpoch s) = true ∨
            (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch)))
    -- At each position, the larger of the effective and actual balance rises by at most its credit.
    (funding : ∀ i, max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) + credits i) :
    -- The potential of `t` with `queue` is at most that of `s` with `beforeQueue` plus the credits.
    fundingPotential t queue ≤ fundingPotential s beforeQueue +
      -- The credits are summed over the registry positions of `s`.
      ∑ i ∈ Finset.range s.validators.data.size, credits i := by
  unfold fundingPotential
  rw [size, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i member
  have inside := Finset.mem_range.mp member
  have found : s.validators.data[i]? = some s.validators.data[i] := by simp [inside]
  obtain ⟨w, read, lifecycle⟩ := life.validators i _ found
  simp only [found, read, Option.map_some, Option.getD_some]
  by_cases chosen : (isActiveValidator w (getCurrentEpoch t) ||
      (decide (getCurrentEpoch t < w.activationEpoch) &&
        decide (getCurrentEpoch t < w.exitEpoch)) ||
      queue.any (fun c => c.sourceIndex.toNat == i)) = true
  · have prior : (isActiveValidator s.validators.data[i] (getCurrentEpoch s) ||
        (decide (getCurrentEpoch s < s.validators.data[i].activationEpoch) &&
          decide (getCurrentEpoch s < s.validators.data[i].exitEpoch)) ||
        beforeQueue.any (fun c => c.sourceIndex.toNat == i)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at chosen ⊢
      rcases chosen with recent | queued
      · exact Or.inl (funding_lifecycle_support lifecycle epochs recent)
      · rcases pending i queued with queued | ⟨v, same, recent⟩
        · exact Or.inr queued
        · have equal := Option.some.inj (found.symm.trans same)
          exact Or.inl (equal ▸ recent)
    simpa only [chosen, prior, ↓reduceIte] using funding i
  · split <;> simp_all

private theorem funding_balance_change {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (registry : t.validators = s.validators)
    (slot : t.slot = s.slot) :
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ Finset.range s.validators.data.size,
        (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  apply fundingPotential_change queue queue _ (congrArg (·.data.size) registry)
    (.of_data (congrArg (·.data) registry)) (by rw [epoch]) (fun _ h => Or.inl h)
  intro i
  have effective : effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, s⟩ i := by
    simp [effectiveAt, registry]
  rw [effective]
  omega

private theorem funding_append {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (v : Validator) (amount : Gwei)
    (registry : t.validators.data = s.validators.data.push v)
    (balances : t.balances.data = s.balances.data.push amount)
    (matched : BalancesMatch s) (slot : t.slot = s.slot) :
    fundingPotential t queue ≤ fundingPotential s queue +
      max v.effectiveBalance.toNat amount.toNat := by
  change s.balances.data.size = s.validators.data.size at matched
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  unfold fundingPotential
  rw [registry, Array.size_push, Finset.sum_range_succ]
  have old : (∑ i ∈ Finset.range s.validators.data.size,
      ((s.validators.data.push v)[i]?.map fun w =>
        if isActiveValidator w (getCurrentEpoch t) ||
            (decide (getCurrentEpoch t < w.activationEpoch) &&
              decide (getCurrentEpoch t < w.exitEpoch)) ||
            queue.any (fun c => c.sourceIndex.toNat == i) then
          max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i)
        else 0).getD 0) =
      ∑ i ∈ Finset.range s.validators.data.size,
        (s.validators.data[i]?.map fun w =>
          if isActiveValidator w (getCurrentEpoch s) ||
              (decide (getCurrentEpoch s < w.activationEpoch) &&
                decide (getCurrentEpoch s < w.exitEpoch)) ||
              queue.any (fun c => c.sourceIndex.toNat == i) then
            max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i)
          else 0).getD 0 := by
    apply Finset.sum_congr rfl
    intro i member
    have inside := Finset.mem_range.mp member
    have balanceInside : i < s.balances.data.size := by simpa [matched] using inside
    simp only [effectiveAt, actualBalanceAt, registry, balances,
      Array.getElem?_push_lt inside, Array.getElem?_push_lt balanceInside,
      getElem?_pos s.validators.data i inside, getElem?_pos s.balances.data i balanceInside,
      epoch]
  rw [old]
  apply Nat.add_le_add_left
  have lastBalance : (s.balances.data.push amount)[s.validators.data.size]? = some amount := by
    rw [← matched, Array.getElem?_push_size]
  simp only [effectiveAt, actualBalanceAt, registry, balances, lastBalance,
    Array.getElem?_push_size, Option.map_some, Option.getD_some]
  split <;> omega

/-- Adding a validator raises the potential by at most its amount. -/
theorem funding_registration {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) {key : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (matched : BalancesMatch s)
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s key credentials amount extras = .ok t) :
    fundingPotential t queue ≤ fundingPotential s queue + amount.toNat := by
  obtain ⟨registry, balances⟩ := addValidatorToRegistry_push ok matched
  have cap := UInt64.le_iff_toNat_le.mp
    (getValidatorFromDeposit_effectiveBalance_le (preset := preset) (fork := fork)
      (extras := extras) key credentials amount)
  simpa only [Nat.max_eq_right cap] using
    funding_append queue _ amount registry balances matched (addValidatorToRegistry_slot ok)

/-- Effective-balance updates do not raise the potential. -/
theorem funding_effective_updates {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (ok : processEffectiveBalanceUpdates s = .ok t) :
    fundingPotential t queue ≤ fundingPotential s queue := by
  have slot := (frame_processEffectiveBalanceUpdates ok).slot
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  have bound := fundingPotential_change queue queue (fun _ => 0)
    (sameSizes_processEffectiveBalanceUpdates ok).1
    (registryLifecycle_processEffectiveBalanceUpdates ok)
    (by rw [epoch]) (fun _ h => Or.inl h)
    (fun i => by simpa using processEffectiveBalanceUpdates_max_le ok i)
  simpa using bound

private theorem fundingPotential_transfer {fork : Fork} {s t : BeaconState preset fork}
    -- The consolidation at the front, the rest of the queue, its source and the amount moved.
    (c : PendingConsolidation) (rest : List PendingConsolidation) (v : Validator) (moved : Nat)
    -- The registry stays.
    (registry : t.validators = s.validators)
    -- The slot stays.
    (slot : t.slot = s.slot)
    -- The source of `c` is the validator `v` at `s`.
    (found : s.validators.data[c.sourceIndex.toNat]? = some v)
    -- The source is not active at the current epoch.
    (inactive : isActiveValidator v (getCurrentEpoch s) = false)
    -- The activation epoch of the source is at or before the current epoch.
    (activated : v.activationEpoch ≤ getCurrentEpoch s)
    -- No consolidation of `rest` has the same source.
    (absent : ∀ d ∈ rest, d.sourceIndex ≠ c.sourceIndex)
    -- The amount moved is at most the effective balance of the source.
    (funded : moved ≤ v.effectiveBalance.toNat)
    -- Only the balance of the target of `c` may rise, by at most the amount moved.
    (balances : ∀ i, actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i +
      if i = c.targetIndex.toNat then moved else 0) :
    -- The potential of `t` with `rest` is at most that of `s` with `c` in front.
    fundingPotential t rest ≤ fundingPotential s (c :: rest) := by
  let before := fun i => (s.validators.data[i]?.map fun w =>
    if isActiveValidator w (getCurrentEpoch s) ||
        (decide (getCurrentEpoch s < w.activationEpoch) &&
          decide (getCurrentEpoch s < w.exitEpoch)) ||
        (c :: rest).any (fun d => d.sourceIndex.toNat == i) then
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) else 0).getD 0
  let after := fun i => (t.validators.data[i]?.map fun w =>
    if isActiveValidator w (getCurrentEpoch t) ||
        (decide (getCurrentEpoch t < w.activationEpoch) &&
          decide (getCurrentEpoch t < w.exitEpoch)) ||
        rest.any (fun d => d.sourceIndex.toNat == i) then
      max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) else 0).getD 0
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  have effective : ∀ i, effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, s⟩ i := by
    intro i; simp [effectiveAt, registry]
  have point : ∀ i, after i + (if i = c.sourceIndex.toNat then moved else 0) ≤
      before i + (if i = c.targetIndex.toNat then moved else 0) := by
    intro i
    by_cases source : i = c.sourceIndex.toNat
    · subst i
      have noSource : rest.any (fun d => d.sourceIndex.toNat == c.sourceIndex.toNat) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨d, member, eq⟩ := List.any_eq_true.mp yes
        exact absent d member (UInt64.toNat_inj.mp (by simpa using eq))
      simp only [after, before, registry, epoch, found, Option.map_some, Option.getD_some,
        inactive, UInt64.not_lt.mpr activated, decide_false, Bool.false_and, Bool.false_or,
        noSource, Bool.false_eq_true, ↓reduceIte, List.any_cons, beq_self_eq_true, Bool.true_or,
        Nat.zero_add]
      have eff : effectiveAt ⟨fork, s⟩ c.sourceIndex.toNat = v.effectiveBalance.toNat := by
        simp [effectiveAt, found]
      rw [eff]
      omega
    · have credit := balances i
      cases read : s.validators.data[i]? with
      | none => simp [after, before, registry, read, source]
      | some w =>
        simp only [after, before, registry, epoch, read, Option.map_some, Option.getD_some,
          effective, source, ↓reduceIte, Nat.add_zero, List.any_cons,
          show (c.sourceIndex.toNat == i) = false by simp [Ne.symm source], Bool.false_or]
        split <;> omega
  have total := Finset.sum_le_sum (s := Finset.range s.validators.data.size)
    (fun i _ => point i)
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    inside, ↓reduceIte] at total
  change (∑ i ∈ Finset.range t.validators.data.size, after i) ≤
    ∑ i ∈ Finset.range s.validators.data.size, before i
  rw [registry]
  split at total <;> omega

private theorem funding_transfer_balances {fork : Fork} {s lowered t : BeaconState preset fork}
    {source target : ValidatorIndex} {amount : Gwei}
    (debit : decreaseBalance s source amount = .ok lowered)
    (credit : increaseBalance lowered target amount = .ok t) :
    ∀ i, actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i +
      if i = target.toNat then amount.toNat else 0 := by
  intro i
  cases found : s.balances.data[i]? with
  | some balance =>
    obtain ⟨low, lowFound, lowEq⟩ := balance_decreaseBalance debit found
    obtain ⟨high, highFound, highEq⟩ := balance_increaseBalance credit lowFound
    simp only [actualBalanceAt, found, highFound, Option.map_some, Option.getD_some]
    by_cases hs : source.toNat = i <;> by_cases ht : target.toNat = i <;>
      simp_all
    omega
  | none =>
    have size := (sameSizes_increaseBalance credit).2.trans (sameSizes_decreaseBalance debit).2
    have outside := Array.getElem?_eq_none_iff.mp found
    have final : t.balances.data[i]? = none := Array.getElem?_eq_none (by omega)
    simp [actualBalanceAt, found, final]

/-- The pass of pending consolidations does not raise the potential, even with extra supports. -/
theorem funding_pass_consolidations_extra {fork : Fork} {next : Epoch}
    -- The withdrawal delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Extra supports that the potential also counts.
    (extra : List PendingConsolidation) :
    -- For every queue, state `s` and result of the pass, the facts below hold.
    ∀ {queue : List PendingConsolidation} {s : BeaconState preset fork} {result},
      -- The pass over the queue against the epoch `next` succeeds with `result`.
      passPendingConsolidations next s queue = .ok result →
      -- The epoch `next` follows the current epoch of `s`.
      next.toNat = (getCurrentEpoch s).toNat + 1 →
      -- The sources of the queue are distinct.
      (queue.map (·.sourceIndex)).Nodup →
      -- Each source of the queue names a validator activated at or before the current epoch.
      (∀ c ∈ queue, ∃ v, s.validators.data[c.sourceIndex.toNat]? = some v ∧
        v.activationEpoch ≤ getCurrentEpoch s ∧
        -- Its withdrawable epoch is at least its exit epoch plus the withdrawal delay.
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat) →
      -- No extra source can withdraw at `next`, so the pass never moves it.
      (∀ d ∈ extra, ∃ w, s.validators.data[d.sourceIndex.toNat]? = some w ∧
        next < w.withdrawableEpoch) →
      -- The potential with the unread queue and the extras is at most the one before the pass.
      fundingPotential result.1 (queue.drop result.2 ++ extra) ≤ fundingPotential s (queue ++ extra)
  | [], s, result, ok, _, _, _, _ => by
    cases ok
    exact Nat.le_refl _
  | c :: rest, s, result, ok, nextEq, distinct, sources, kept => by
    have distinct' := List.nodup_cons.mp distinct
    obtain ⟨v, found, activated, ordered⟩ := sources c (by simp)
    have read : getValidator s c.sourceIndex = .ok v := by simp [getValidator, found]
    unfold passPendingConsolidations at ok
    rw [show liftAccessor (getValidator s c.sourceIndex) =
      (Except.ok v : Except TransitionError _) by simp [read, liftAccessor, Except.mapError]] at ok
    simp only [bind_ok_iff, Except.ok.injEq, exists_eq_left'] at ok
    by_cases slashed : v.slashed = true
    · simp only [slashed, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨result', passed, rfl⟩ := ok
      have ih := funding_pass_consolidations_extra delay extra passed nextEq distinct'.2
        (fun d member => sources d (List.mem_cons_of_mem c member)) kept
      exact ih.trans (fundingPotential_mono s (fun d member => List.mem_cons_of_mem c member))
    · simp only [slashed] at ok
      by_cases waits : next < v.withdrawableEpoch
      · simp only [waits, ↓reduceIte, pure, Except.pure] at ok
        cases ok
        exact Nat.le_refl _
      · simp only [waits, ↓reduceIte, pure, Except.pure] at ok
        obtain ⟨balance, balanceOk, ok⟩ := bind_ok_iff.mp ok
        simp only [bind_ok_iff, Except.ok.injEq] at ok
        obtain ⟨lowered, loweredOk, raised, raisedOk, result', passed, rfl⟩ := ok
        have debit := liftAccessor_ok.mp loweredOk
        have credit := liftAccessor_ok.mp raisedOk
        have registry := (increaseBalance_validators credit).trans
          (decreaseBalance_validators debit)
        have slot : raised.slot = s.slot :=
          (frame_increaseBalance credit).slot.trans (frame_decreaseBalance debit).slot
        have epoch : getCurrentEpoch raised = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
        have ih := funding_pass_consolidations_extra delay extra passed (epoch ▸ nextEq)
          distinct'.2 (by
            intro d member
            obtain ⟨w, found, activated, ordered⟩ := sources d (List.mem_cons_of_mem c member)
            exact ⟨w, by rw [registry]; exact found, epoch ▸ activated, ordered⟩)
          (fun d member => by rw [registry]; exact kept d member)
        have one := fundingPotential_transfer c (rest ++ extra) v
          (min balance v.effectiveBalance).toNat registry slot found
          (funding_source_inactive v _ _ nextEq delay ordered (UInt64.not_lt.mp waits))
          activated (by
            intro d member equal
            rcases List.mem_append.mp member with old | added
            · exact distinct'.1 (List.mem_map.mpr ⟨d, old, equal⟩)
            -- An extra support cannot withdraw at `next`, and the source can.
            · obtain ⟨w, read, later⟩ := kept d added
              rw [equal, found] at read
              cases read
              exact waits later)
          (UInt64.le_iff_toNat_le.mp Std.min_le_right) (funding_transfer_balances debit credit)
        exact ih.trans one

/-- The pass of pending consolidations does not raise the potential of its own queue. -/
private theorem funding_pass_consolidations {fork : Fork} {next : Epoch}
    -- The withdrawal delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The queue, the state and the result of the pass.
    {queue : List PendingConsolidation} {s : BeaconState preset fork} {result}
    -- The pass over the queue against the epoch `next` succeeds with `result`.
    (ok : passPendingConsolidations next s queue = .ok result)
    -- The epoch `next` follows the current epoch of `s`.
    (nextEq : next.toNat = (getCurrentEpoch s).toNat + 1)
    -- The sources of the queue are distinct.
    (distinct : (queue.map (·.sourceIndex)).Nodup)
    -- Each source of the queue names a validator activated at or before the current epoch.
    (sources : ∀ c ∈ queue, ∃ v, s.validators.data[c.sourceIndex.toNat]? = some v ∧
      v.activationEpoch ≤ getCurrentEpoch s ∧
      -- Its withdrawable epoch is at least its exit epoch plus the withdrawal delay.
      v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        v.withdrawableEpoch.toNat) :
    -- The potential with the unread queue is at most the one before the pass.
    fundingPotential result.1 (queue.drop result.2) ≤ fundingPotential s queue := by
  simpa only [List.append_nil] using
    funding_pass_consolidations_extra delay [] ok nextEq distinct sources (by simp)

private theorem funding_consolidations {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The withdrawal delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The sources of the pending consolidations of `s` are distinct.
    (distinct : ((s.pendingConsolidations electra).data.toList.map (·.sourceIndex)).Nodup)
    -- Each source names a validator activated at or before the current epoch.
    (sources : ∀ c ∈ (s.pendingConsolidations electra).data.toList,
      ∃ v, s.validators.data[c.sourceIndex.toNat]? = some v ∧
        v.activationEpoch ≤ getCurrentEpoch s ∧
        -- Its withdrawable epoch is at least its exit epoch plus the withdrawal delay.
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat)
    -- The pending consolidations pass succeeds from `s` with `t`.
    (ok : processPendingConsolidations s electra = .ok t) :
    -- The funded stake of `t` is at most that of `s`.
    fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ := by
  obtain ⟨fits, passed, read, left, pass, queue, rfl⟩ := processPendingConsolidations_eq ok
  have nextEq : (getCurrentEpoch s + 1).toNat = (getCurrentEpoch s).toNat + 1 := by
    simpa using Uint64.toNat_add_of_lt (a := getCurrentEpoch s) (b := 1) (by simpa using fits)
  have bound := funding_pass_consolidations delay pass nextEq distinct sources
  rw [← fundingPotential_eq, ← fundingPotential_eq]
  simp only [fundingSources, electra, ↓reduceDIte]
  convert bound using 1
  simp only [fundingPotential, queue, Array.toList_extract, List.drop_eq_extract,
    Array.length_toList, effectiveAt, actualBalanceAt, getCurrentEpoch]
  congr 3

private theorem funding_consolidations_invariant {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (holds : PendingConsolidationInvariant config s)
    (ok : processPendingConsolidations s electra = .ok t) :
    fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ := by
  obtain ⟨distinct, sources⟩ := holds electra
  apply funding_consolidations electra delay distinct ?_ ok
  intro c member
  obtain ⟨v, found, activated, ordered, _⟩ := sources c member
  exact ⟨v, found, activated, ordered⟩

/-- Before Gloas, the deposit churn is at most the activation and exit churn cap. -/
private theorem depositChurnLimitAtFork_le_max {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) {churn : Gwei}
    (churnOk : depositChurnLimitAtFork config s = .ok churn) :
    churn.toNat ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat :=
  Apriori.depositChurnLimitAtFork_le_depositCapFor (gloas := false) (fun _ => early) churnOk

/-- The pending deposits spend at most the carry plus the churn that they read. -/
private theorem funding_deposit_spending_churn {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The pending deposits pass succeeds from `s` with `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- Some `nextEpoch`, `churn`, `available`, `finalizedSlot` and `pass` meet the facts below.
    ∃ nextEpoch churn available finalizedSlot pass,
      -- The epoch after the current one does not overflow, and it is `nextEpoch`.
      liftArith (Uint64.addChecked (getCurrentEpoch s) 1) = .ok nextEpoch ∧
      -- The deposit churn at `s` is `churn`.
      depositChurnLimitAtFork config s = .ok churn ∧
      -- The pass over the queue, from its front, succeeds with `pass`.
      passPendingDeposits config checks (depositWaits s finalizedSlot) nextEpoch available
        s 0 0 #[] (s.pendingDeposits electra).data.toList = .ok pass ∧
      -- The registry after is that of the pass.
      t.validators = pass.1.state.validators ∧
      -- The balances after are those of the pass.
      t.balances = pass.1.state.balances ∧
      -- The amount processed and the churn carried after are at most the carry before plus `churn`.
      pass.1.processed.toNat + (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + churn.toNat := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, availableOk,
    _, passed, validators, balances, _, carried⟩ := processPendingDeposits_pass ok
  refine ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, passed,
    validators, balances, ?_⟩
  have processed := UInt64.le_iff_toNat_le.mp
    (passPendingDeposits_processed_le passed (by simp))
  have availableEq := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp availableOk)).2
  rw [carried]
  split <;> omega

private theorem funding_deposit_spending {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Whether the deposit cap covers the Gloas activation cap, as it must from Gloas on.
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    -- The pending deposits pass succeeds from `s` with `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- Some `nextEpoch`, `churn`, `available`, `finalizedSlot` and `pass` meet the facts below.
    ∃ nextEpoch churn available finalizedSlot pass,
      -- The epoch after the current one does not overflow, and it is `nextEpoch`.
      liftArith (Uint64.addChecked (getCurrentEpoch s) 1) = .ok nextEpoch ∧
      -- The deposit churn at `s` is `churn`.
      depositChurnLimitAtFork config s = .ok churn ∧
      -- The pass over the queue, from its front, succeeds with `pass`.
      passPendingDeposits config checks (depositWaits s finalizedSlot) nextEpoch available
        s 0 0 #[] (s.pendingDeposits electra).data.toList = .ok pass ∧
      -- The registry after is that of the pass.
      t.validators = pass.1.state.validators ∧
      -- The balances after are those of the pass.
      t.balances = pass.1.state.balances ∧
      -- The amount processed and the churn carried after are at most the carry before plus the cap.
      pass.1.processed.toNat + (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + Apriori.depositCapFor config gloas := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, passed,
    validators, balances, bound⟩ := funding_deposit_spending_churn electra ok
  have churnBound := Apriori.depositChurnLimitAtFork_le_depositCapFor flag churnOk
  exact ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, passed,
    validators, balances, by omega⟩

/-- A deposit withdraws no validator by the next epoch that was not withdrawn by it before.

The new validator of a deposit is not withdrawn by the next epoch either.

From PQ a legacy deposit's validator is withdrawable the least delay after the current epoch.

So from PQ the next epoch is at most the current epoch plus the least delay. -/
private theorem funding_deposit_selection {fork : Fork} {s t : BeaconState preset fork}
    {deposit : PendingDeposit} {nextEpoch : Epoch}
    (near : .pq ≤ fork → nextEpoch.toNat ≤
      (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : applyPendingDeposit config checks s deposit = .ok t)
    (i : Nat) (selected : ∀ v, s.validators.data[i]? = some v →
      ¬ v.withdrawableEpoch < nextEpoch) :
    ∀ v, t.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch := by
  intro v found
  have fresh (v : Validator)
      (same : v.withdrawableEpoch = FAR_FUTURE_EPOCH) : ¬ v.withdrawableEpoch < nextEpoch := by
    rw [same, UInt64.lt_iff_toNat_lt]
    have := nextEpoch.toNat_lt
    change ¬ (2 ^ 64 - 1 < nextEpoch.toNat)
    omega
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact selected v found
  · rw [increaseBalance_validators raised] at found
    exact selected v found
  · rcases addValidatorToRegistry_validator added found with old | rfl
    · exact selected v old
    · rcases depositExtras_cases (config := config) (state := s) deposit with
        ⟨-, far⟩ | ⟨late, -, -, withdrawable⟩
      · exact fresh _ far
      · -- A legacy deposit at PQ withdraws the least delay after the current epoch.
        change ¬ (depositExtras config s deposit).withdrawableEpoch < nextEpoch
        rw [UInt64.lt_iff_toNat_lt, withdrawable]
        have := near late
        omega

/-- A deposit to a validator withdrawn by the next epoch changes no balance of one not withdrawn.

It holds at every fork. -/
private theorem funding_withdrawn_deposit {fork : Fork} {s t : BeaconState preset fork}
    {deposit : PendingDeposit} {nextEpoch : Epoch} {exited : Bool}
    (status : depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true))
    (ok : applyPendingDeposit config checks s deposit = .ok t)
    (i : Nat) (selected : ∀ v, s.validators.data[i]? = some v →
      ¬ v.withdrawableEpoch < nextEpoch) :
    actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
  unfold depositTargetStatus at status
  split at status
  · rename_i position found
    simp only [bind_ok_iff] at status
    obtain ⟨index, converted, validator, read, status⟩ := status
    have indexEq := (Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    replace read := getValidator_eq_ok_iff.mp read
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at status
    have withdrawn : validator.withdrawableEpoch < nextEpoch := by
      exact of_decide_eq_true status.2
    have other : i ≠ position := by
      intro same
      subst i
      rw [indexEq] at read
      exact selected validator read withdrawn
    have kept := applyPendingDeposit_known_others found ok i other
    simp only [actualBalanceAt, kept]
  · cases status

private theorem funding_selected_credit {fork : Fork} (s t : BeaconState preset fork)
    (indices : Finset Nat) :
    (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) ≤
      balanceCredits s t := by
  have restrict : (∑ i ∈ indices,
      (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) =
      ∑ i ∈ indices ∩ Finset.range t.balances.data.size,
        (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i inside outside
    have beyond : t.balances.data.size ≤ i := by simpa [inside] using outside
    simp [actualBalanceAt, Array.getElem?_eq_none beyond]
  rw [restrict]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; omega)

private theorem funding_supported_balance_change {fork : Fork} {s t : BeaconState preset fork}
    -- A queue of pending consolidations.
    (queue : List PendingConsolidation)
    -- The registry stays.
    (registry : t.validators = s.validators)
    -- The slot stays.
    (slot : t.slot = s.slot) :
    -- The potential of `t` is at most that of `s` plus a sum over the registry positions of `s`.
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ Finset.range s.validators.data.size,
        -- A validator counts if it is active, not yet activated, or a source in the queue.
        (s.validators.data[i]?.map fun v =>
          if isActiveValidator v (getCurrentEpoch s) ||
              (decide (getCurrentEpoch s < v.activationEpoch) &&
                decide (getCurrentEpoch s < v.exitEpoch)) ||
              queue.any (fun c => c.sourceIndex.toNat == i) then
            -- It adds the rise of its balance.
            actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
          else 0).getD 0 := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  unfold fundingPotential
  rw [registry, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have effective : effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, s⟩ i := by
    simp [effectiveAt, registry]
  cases found : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some, epoch, effective]
    split <;> omega

private theorem funding_withdrawn_support (v : Validator) (epoch : Epoch)
    (ordered : v.exitEpoch ≤ v.withdrawableEpoch) (withdrawn : v.withdrawableEpoch ≤ epoch) :
    isActiveValidator v epoch = false ∧ ¬ epoch < v.exitEpoch := by
  have exited : v.exitEpoch ≤ epoch := UInt64.le_trans ordered withdrawn
  exact ⟨by simp [isActiveValidator, UInt64.not_lt.mpr exited], UInt64.not_lt.mpr exited⟩

private theorem funding_balance_selection {fork : Fork} {s t : BeaconState preset fork}
    -- A queue of pending consolidations.
    (queue : List PendingConsolidation)
    -- The registry stays.
    (registry : t.validators = s.validators)
    -- The slot stays.
    (slot : t.slot = s.slot)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s) :
    -- The potential of `t` is at most that of `s` plus a sum over the registry positions of `s`.
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ Finset.range s.validators.data.size,
        (s.validators.data[i]?.map fun v =>
          -- A validator withdrawable at the current epoch adds its balance rise only if queued.
          if v.withdrawableEpoch ≤ getCurrentEpoch s then
            if queue.any (fun c => c.sourceIndex.toNat == i) then
              actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
            else 0
          -- Any other validator adds the rise of its balance.
          else actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i).getD 0 := by
  apply (funding_supported_balance_change queue registry slot).trans
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  cases found : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    by_cases withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch s
    · have member := Array.mem_of_getElem? found
      obtain ⟨inactive, exited⟩ := funding_withdrawn_support v _ (ordered v member) withdrawn
      simp [withdrawn, inactive, exited]
    · simp only [withdrawn, ↓reduceIte]
      split <;> omega

private theorem funding_pending_deposit {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (matched : BalancesMatch s) {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    fundingPotential t queue ≤ fundingPotential s queue + deposit.amount.toNat := by
  have credit := (deposit_credit_bound s t matched deposit ok).2
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨_, ok⟩
  · omega
  · have bound := funding_balance_change queue (increaseBalance_validators ok)
      (frame_increaseBalance ok).slot
    have selected := funding_selected_credit s t (Finset.range s.validators.data.size)
    omega
  · exact funding_registration queue matched ok

private theorem funding_deposit_monotone {fork : Fork} {s t : BeaconState preset fork}
    (matched : BalancesMatch s) {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) (i : Nat) :
    actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  have zero := (deposit_credit_bound s t matched deposit ok).1
  by_cases inside : i < s.balances.data.size
  · have point := Finset.single_le_sum (f := fun j =>
      actualBalanceAt ⟨fork, s⟩ j - actualBalanceAt ⟨fork, t⟩ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr inside)
    change _ ≤ balanceDebits s t at point
    omega
  · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

private theorem funding_withdrawn_change {fork : Fork} {s t : BeaconState preset fork}
    -- A queue of pending consolidations, a pending deposit, the next epoch and an exit flag.
    (queue : List PendingConsolidation) {deposit : PendingDeposit} {nextEpoch : Epoch}
    {exited : Bool}
    -- The first validator with the key of the deposit is withdrawable before `nextEpoch`.
    (status : depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true))
    -- The epoch `nextEpoch` follows the current epoch of `s`.
    (nextEq : nextEpoch.toNat = (getCurrentEpoch s).toNat + 1)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s)
    -- The pending deposit applies to `s` and gives `t`.
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    -- The potential of `t` is at most that of `s` plus a sum over the registry positions of `s`.
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ Finset.range s.validators.data.size,
        -- Only a queued source withdrawable at the current epoch adds the rise of its balance.
        (s.validators.data[i]?.map fun v =>
          if v.withdrawableEpoch ≤ getCurrentEpoch s ∧
              queue.any (fun c => c.sourceIndex.toNat == i) = true then
            actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
          else 0).getD 0 := by
  -- A withdrawn target is a validator with the key of the deposit, in the form of the registry.
  have known : ∃ position,
      s.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
        some position := by
    unfold depositTargetStatus at status
    split at status
    · exact ⟨_, by assumption⟩
    · cases status
  obtain ⟨position, found⟩ := known
  have registry : t.validators = s.validators := (applyPendingDeposit_known_registry found ok).1
  apply (funding_balance_selection queue registry (frame_applyPendingDeposit ok).slot
    ordered).trans
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  cases read : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    by_cases withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch s
    · simp [withdrawn]
    · have unchanged := funding_withdrawn_deposit status ok i (by
        intro w same
        have equal := Option.some.inj (read.symm.trans same)
        subst w
        rw [UInt64.lt_iff_toNat_lt]
        have after := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp withdrawn)
        omega)
      simp [withdrawn, unchanged]

private theorem funding_withdrawn_selected {fork : Fork} {s t : BeaconState preset fork}
    -- A queue of pending consolidations and a set of selected registry positions.
    (queue : List PendingConsolidation) (indices : Finset Nat)
    -- A pending deposit, the next epoch and an exit flag.
    {deposit : PendingDeposit} {nextEpoch : Epoch} {exited : Bool}
    -- The first validator with the key of the deposit is withdrawable before `nextEpoch`.
    (status : depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true))
    -- The epoch `nextEpoch` follows the current epoch of `s`.
    (nextEq : nextEpoch.toNat = (getCurrentEpoch s).toNat + 1)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s)
    -- No queued source outside the selected positions is withdrawable before `nextEpoch`.
    (selected : ∀ i, i ∉ indices → queue.any (fun c => c.sourceIndex.toNat == i) = true →
      ∀ v, s.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch)
    -- The pending deposit applies to `s` and gives `t`.
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    -- The potential of `t` is at most that of `s` plus a sum over the selected positions.
    fundingPotential t queue ≤ fundingPotential s queue +
      -- Each selected position adds the rise of its balance.
      ∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
  apply (funding_withdrawn_change queue status nextEq ordered ok).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i ∈ Finset.range s.validators.data.size,
        if i ∈ indices then actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
        else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases inside : i ∈ indices
      · simp only [inside, ↓reduceIte]
        cases read : s.validators.data[i]? with
        | none => simp
        | some v => simp only [Option.map_some, Option.getD_some]; split <;> omega
      simp only [inside, ↓reduceIte]
      cases read : s.validators.data[i]? with
      | none => simp
      | some v =>
        simp only [Option.map_some, Option.getD_some]
        split
        · rename_i supported
          have notWithdrawn := selected i inside supported.2 v read
          have withdrawn := UInt64.le_iff_toNat_le.mp supported.1
          rw [UInt64.lt_iff_toNat_lt] at notWithdrawn
          omega
        · omega
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => (Finset.mem_filter.mp hi).2) (by intros; omega)

private theorem funding_pass_monotone {fork : Fork} {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei} {deposits : List PendingDeposit}
    {s : BeaconState preset fork} {processed : Gwei} {count : Nat}
    {postponed : Array PendingDeposit} {pass}
    (ok : passPendingDeposits config checks stop nextEpoch available s processed count
      postponed deposits = .ok pass) (matched : BalancesMatch s) :
    ∀ i, actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, pass.1.state⟩ i := by
  obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied ok
  have bound := foldlM_ok_invariant (fun t => BalancesMatch t ∧
      ∀ i, actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i)
    (fun a deposit b prior credited =>
      ⟨(applyPendingDeposit_kept credited).1 prior.1,
        fun i => (prior.2 i).trans (funding_deposit_monotone prior.1 credited i)⟩)
    (show BalancesMatch s ∧ ∀ i, actualBalanceAt ⟨fork, s⟩ i ≤
      actualBalanceAt ⟨fork, s⟩ i from ⟨matched, fun _ => le_rfl⟩) facts.applies
  exact bound.2

private theorem funding_pass_potential {fork : Fork} {stop : PendingDeposit → Bool}
    -- The stop test, the next epoch, the churn available, a consolidation queue and a selection.
    {nextEpoch : Epoch} {available : Gwei} (queue : List PendingConsolidation)
    (indices : Finset Nat) (delay : .pq ≤ fork → config.WithdrawalDelayPositive) :
    -- Take any deposits, state `s`, amount processed, count, postponed deposits and pass.
    ∀ {deposits : List PendingDeposit} {s : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      -- The pass over the deposits succeeds with `pass`.
      passPendingDeposits config checks stop nextEpoch available s processed count postponed
        deposits = .ok pass → BalancesMatch s → ExitsOrdered s →
      -- The epoch `nextEpoch` follows the current epoch of `s`.
      nextEpoch.toNat = (getCurrentEpoch s).toNat + 1 →
      -- No queued source outside the selected positions is withdrawable before `nextEpoch`.
      (∀ i, i ∉ indices → queue.any (fun c => c.sourceIndex.toNat == i) = true →
        -- Each validator of `s` activates no later than it exits.
        ∀ v, s.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch) →
      -- The potential after, plus the amount processed before the pass, is at most a sum.
      fundingPotential pass.1.state queue + processed.toNat ≤
        -- The sum counts the potential before and the amount processed after the pass.
        fundingPotential s queue + pass.1.processed.toNat +
          -- It adds the balance rises at the selected positions.
          ∑ i ∈ indices,
            (actualBalanceAt ⟨fork, pass.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i)
  | [], _, _, _, _, _, ok, _, _, _, _ => by cases ok; simp
  | deposit :: rest, s, processed, count, postponed, pass, ok, matched, ordered,
      nextEq, selected => by
    -- From PQ a legacy deposit's validator is withdrawable no earlier than the next epoch.
    have near : .pq ≤ fork → nextEpoch.toNat ≤
        (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
      intro pq
      have positive := delay pq
      unfold Config.WithdrawalDelayPositive at positive
      omega
    unfold passPendingDeposits at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok; simp
    split at ok
    · cases ok
    rename_i status statusOk
    split at ok
    · rename_i withdrawn
      split at ok
      · cases ok
      rename_i t credited
      split at ok
      · cases ok
      rename_i result passed
      cases ok
      have frame := frame_applyPendingDeposit credited
      have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, frame.slot]
      have ih := funding_pass_potential queue indices delay (deposits := rest) passed
        (frame.balancesMatch matched) (frame.exitsOrdered ordered) (epoch ▸ nextEq)
        (fun i outside pending =>
          funding_deposit_selection near credited i (selected i outside pending))
      have one := funding_withdrawn_selected queue indices (exited := status.1)
        (by
          have equal : status = (status.1, true) := by cases status; simp_all
          exact equal ▸ (liftAccessor_ok.mp statusOk)) nextEq ordered selected credited
      have sums : (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
          (∑ i ∈ indices,
            (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, t⟩ i)) =
          ∑ i ∈ indices,
            (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have := funding_deposit_monotone matched credited i
        have := funding_pass_monotone passed (frame.balancesMatch matched) i
        omega
      dsimp only at ⊢
      omega
    split at ok
    · split at ok
      · cases ok
      rename_i passed
      cases ok
      exact funding_pass_potential queue indices delay (deposits := rest) passed
        matched ordered nextEq selected
    split at ok
    · cases ok
    rename_i total totalOk
    split at ok
    · cases ok; simp
    split at ok
    · cases ok
    rename_i t credited
    split at ok
    · cases ok
    rename_i result passed
    cases ok
    have frame := frame_applyPendingDeposit credited
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, frame.slot]
    have ih := funding_pass_potential queue indices delay (deposits := rest) passed
      (frame.balancesMatch matched) (frame.exitsOrdered ordered) (epoch ▸ nextEq)
      (fun i outside pending =>
        funding_deposit_selection near credited i (selected i outside pending))
    have one := funding_pending_deposit queue matched credited
    have spent := (Uint64.addChecked_ok_iff.mp
      (mapError_ok_iff.mp (liftAccessor_ok.mp totalOk))).2
    have sums : (∑ i ∈ indices,
        (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, t⟩ i)) ≤
        ∑ i ∈ indices,
          (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
      apply Finset.sum_le_sum
      intro i _
      have := funding_deposit_monotone matched credited i
      omega
    dsimp only at ⊢
    omega

private theorem funding_pending_potential {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Whether the deposit cap covers the Gloas activation cap, as it must from Gloas on.
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    -- From PQ, the least withdrawal delay of the configuration is positive.
    (delay : .pq ≤ fork → config.WithdrawalDelayPositive)
    -- A queue of pending consolidations and a set of selected registry positions.
    (queue : List PendingConsolidation) (indices : Finset Nat)
    -- Each validator of `s` has one balance.
    (matched : BalancesMatch s)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s)
    -- No queued source outside the selected positions is withdrawable at the current epoch.
    (selected : ∀ i, i ∉ indices → queue.any (fun c => c.sourceIndex.toNat == i) = true →
      ∀ v, s.validators.data[i]? = some v →
        (getCurrentEpoch s).toNat < v.withdrawableEpoch.toNat)
    -- The pending deposits pass succeeds from `s` with `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- The potential and the churn carried after are at most a sum.
    fundingPotential t queue + (t.depositBalanceToConsume electra).toNat ≤
      -- The sum counts the potential and the churn carried before.
      fundingPotential s queue + (s.depositBalanceToConsume electra).toNat +
        -- It adds the deposit cap.
        Apriori.depositCapFor config gloas +
        -- It adds the balance rises at the selected positions.
        ∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
  obtain ⟨next, churn, available, finalized, pass, nextOk, _, passed, registry, balances, spent⟩ :=
    funding_deposit_spending electra gloas flag ok
  have nextEq := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  simp only [UInt64.toNat_one] at nextEq
  have bound := funding_pass_potential queue indices delay passed matched ordered
    nextEq (by
      intro i outside pending v read
      have later := selected i outside pending v read
      rw [UInt64.lt_iff_toNat_lt]
      omega)
  obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied passed
  have slot : pass.1.state.slot = s.slot :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => b.slot = a.slot)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => (frame_applyPendingDeposit ok).slot) facts.applies
  have finalSlot : t.slot = pass.1.state.slot :=
    (frame_processPendingDeposits ok).slot.trans slot.symm
  have potential : fundingPotential t queue = fundingPotential pass.1.state queue := by
    simp only [fundingPotential, registry, balances, effectiveAt, actualBalanceAt,
      getCurrentEpoch, finalSlot]
    congr 3
  have credits : (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) =
      ∑ i ∈ indices,
        (actualBalanceAt ⟨fork, pass.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
    simp only [actualBalanceAt, balances]
  simp only [UInt64.toNat_zero, Nat.add_zero] at bound
  rw [potential, credits]
  omega

/-- Pending deposits raise the potential by at most one epoch of churn and the withdrawn credit. -/
theorem funding_pending_funded_extra {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Whether the deposit cap covers the Gloas activation cap, as it must from Gloas on.
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (delay : .pq ≤ fork → config.WithdrawalDelayPositive)
    -- Each validator of `s` has one balance.
    (matched : BalancesMatch s)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s)
    -- Extra supports that the potential also counts.
    (extra : List PendingConsolidation)
    -- No extra source is withdrawable yet, so its deposits are applied, not postponed.
    (later : ∀ d ∈ extra, ∀ v, s.validators.data[d.sourceIndex.toNat]? = some v →
      (getCurrentEpoch s).toNat < v.withdrawableEpoch.toNat)
    -- The pending deposits pass succeeds from `s` with `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- The potential after, with its own queue and the extras, and the carry are at most a sum.
    fundingPotential t (fundingSources t ++ extra) + (t.depositBalanceToConsume electra).toNat ≤
      -- The sum counts the potential before, with its own queue and the extras, and the carry.
      fundingPotential s (fundingSources s ++ extra) + (s.depositBalanceToConsume electra).toNat +
        -- It adds the deposit cap, which bounds one epoch of churn.
        Apriori.depositCapFor config gloas +
        -- It adds the withdrawn credit, still over the sources of the state's own queue.
        withdrawnConsolidationCredit { source := .deposits
                                       before := ⟨fork, s⟩
                                       after := ⟨fork, t⟩
                                       creditLimit := 0
                                       debitLimit := 0 } := by
  let indices := (Finset.range s.validators.data.size).filter fun i =>
    (s.validators.data[i]?.map fun v =>
      v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat ∧
        (s.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)).getD false
  have bound := funding_pending_potential electra gloas flag delay
    ((s.pendingConsolidations electra).data.toList ++ extra) indices matched ordered
    (by
      intro i outside pending v read
      rw [List.any_append, Bool.or_eq_true] at pending
      rcases pending with pending | added
      · have inside := (Array.getElem?_eq_some_iff.mp read).1
        have notWithdrawn : ¬ v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat := by
          intro withdrawn
          apply outside
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr inside, ?_⟩
          simpa only [read, Option.map_some, Option.getD_some, ← Array.any_toList] using
            And.intro withdrawn pending
        omega
      · obtain ⟨d, member, same⟩ := List.any_eq_true.mp added
        have index : d.sourceIndex.toNat = i := by simpa using same
        exact later d member v (index ▸ read))
    ok
  have credit : (∑ i ∈ indices,
      (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) =
      withdrawnConsolidationCredit ⟨.deposits, ⟨fork, s⟩, ⟨fork, t⟩, 0, 0⟩ := by
    unfold withdrawnConsolidationCredit
    simp only [electra, ↓reduceDIte]
    rw [funding_sum_zipIdx s.validators.data.toList (fun v i =>
      if decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat) &&
          (s.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i) then
        actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i else 0)]
    simp only [indices, Finset.sum_filter, Array.length_toList, Array.getElem?_toList]
    apply Finset.sum_congr rfl
    intro i _
    cases read : s.validators.data[i]? with
    | none => simp
    | some v => simp [Bool.and_eq_true]
  have queue := processPendingDeposits_pendingConsolidations ok
  rw [credit] at bound
  simpa only [fundingSources, electra, ↓reduceDIte, queue] using bound

private theorem funding_pending_funded {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Whether the deposit cap covers the Gloas activation cap, as it must from Gloas on.
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (delay : .pq ≤ fork → config.WithdrawalDelayPositive)
    -- Each validator of `s` has one balance.
    (matched : BalancesMatch s)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s)
    -- The pending deposits pass succeeds from `s` with `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- The funded stake and the churn carried after are at most a sum.
    fundedStake ⟨fork, t⟩ + (t.depositBalanceToConsume electra).toNat ≤
      -- The sum counts the funded stake and the churn carried before.
      fundedStake ⟨fork, s⟩ + (s.depositBalanceToConsume electra).toNat +
        -- It adds the deposit cap.
        Apriori.depositCapFor config gloas +
        -- It adds the credit to withdrawn sources of pending consolidations.
        withdrawnConsolidationCredit { source := .deposits
                                       before := ⟨fork, s⟩
                                       after := ⟨fork, t⟩
                                       creditLimit := 0
                                       debitLimit := 0 } := by
  rw [← fundingPotential_eq s, ← fundingPotential_eq t]
  simpa only [List.append_nil] using funding_pending_funded_extra electra gloas flag delay
    matched ordered [] (by simp) ok

/-- The pending deposits and consolidations raise the funding by at most one epoch of churn. -/
theorem funding_pending_balances {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Whether the deposit cap covers the Gloas activation cap, as it must from Gloas on.
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    -- The withdrawal delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Each validator of `s` has one balance.
    (matched : BalancesMatch s)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s)
    -- The pending sources are distinct, activated, with an assigned exit and the withdrawal delay.
    (pending : PendingConsolidationInvariant config s)
    -- The pending balances pass succeeds from `s` with `t`.
    (ok : processPendingBalances config checks s = .ok t) :
    -- The pending deposits give a state `deposited`.
    ∃ deposited, processPendingDeposits config checks s electra = .ok deposited ∧
      -- The pending consolidations then give `t`.
      processPendingConsolidations deposited electra = .ok t ∧
      -- The funded stake and the churn carried after are at most a sum.
      fundedStake ⟨fork, t⟩ + (t.depositBalanceToConsume electra).toNat ≤
        -- The sum counts the funded stake and the churn carried before.
        fundedStake ⟨fork, s⟩ + (s.depositBalanceToConsume electra).toNat +
          -- It adds the deposit cap, which bounds one epoch of churn.
          Apriori.depositCapFor config gloas +
          -- The deposit credit of withdrawn validators is the only other credit.
          withdrawnConsolidationCredit
            { source := .deposits
              before := ⟨fork, s⟩
              after := ⟨fork, deposited⟩
              creditLimit := 0
              debitLimit := 0 } := by
  simp only [processPendingBalances, electra, ↓reduceDIte, bind_ok_iff] at ok
  obtain ⟨deposited, depositedOk, consolidatedOk⟩ := ok
  have deposit := funding_pending_funded electra gloas flag
    (fun _ => by unfold Config.WithdrawalDelayPositive; omega) matched ordered depositedOk
  have consolidate := funding_consolidations_invariant electra delay
    (pending.pendingDeposits depositedOk) consolidatedOk
  have carry := depositCarryLaws.processPendingConsolidations consolidatedOk
  refine ⟨deposited, depositedOk, consolidatedOk, ?_⟩
  rw [carry]
  omega

private theorem funding_pass_selected {fork : Fork} {stop : PendingDeposit → Bool}
    -- The stop test, the next epoch, the churn available and a set of selected positions.
    {nextEpoch : Epoch} {available : Gwei} (indices : Finset Nat)
    (delay : .pq ≤ fork → config.WithdrawalDelayPositive) :
    -- Take any deposits, state `s`, amount processed, count, postponed deposits and pass.
    ∀ {deposits : List PendingDeposit} {s : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      -- The pass over the deposits succeeds with `pass`.
      passPendingDeposits config checks stop nextEpoch available s processed count postponed
        -- Each validator of `s` has one balance.
        deposits = .ok pass → BalancesMatch s →
      nextEpoch.toNat = (getCurrentEpoch s).toNat + 1 →
      -- No selected validator is withdrawable before `nextEpoch`.
      (∀ i ∈ indices, ∀ v, s.validators.data[i]? = some v →
        ¬ v.withdrawableEpoch < nextEpoch) →
      -- The selected balance rises and the amount processed before are at most the amount after.
      (∑ i ∈ indices,
        (actualBalanceAt ⟨fork, pass.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
          processed.toNat ≤ pass.1.processed.toNat
  | [], _, _, _, _, _, ok, _, _, _ => by cases ok; simp
  | deposit :: rest, s, processed, count, postponed, pass, ok, matched, nextEq, selected => by
    -- From PQ a legacy deposit's validator is withdrawable no earlier than the next epoch.
    have near : .pq ≤ fork → nextEpoch.toNat ≤
        (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
      intro pq
      have positive := delay pq
      unfold Config.WithdrawalDelayPositive at positive
      omega
    unfold passPendingDeposits at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok; simp
    split at ok
    · cases ok
    rename_i status statusOk
    split at ok
    · rename_i withdrawn
      split at ok
      · cases ok
      rename_i t credited
      split at ok
      · cases ok
      rename_i result passed
      cases ok
      have chosen := fun i hi => funding_deposit_selection near credited i (selected i hi)
      have epoch : getCurrentEpoch t = getCurrentEpoch s := by
        simp [getCurrentEpoch, (frame_applyPendingDeposit credited).slot]
      have ih := funding_pass_selected indices delay (deposits := rest) passed
        ((applyPendingDeposit_kept credited).1 matched) (epoch ▸ nextEq) chosen
      have unchanged : ∀ i ∈ indices,
          actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
        intro i hi
        apply funding_withdrawn_deposit (exited := status.1) _ credited i (selected i hi)
        have eq : status = (status.1, true) := by cases status; simp_all
        exact eq ▸ (liftAccessor_ok.mp statusOk)
      simpa only [Finset.sum_congr rfl (fun i hi => congrArg
        (fun n => actualBalanceAt ⟨fork, result.1.state⟩ i - n) (unchanged i hi))] using ih
    split at ok
    · split at ok
      · cases ok
      rename_i passed
      cases ok
      exact funding_pass_selected indices delay (deposits := rest) passed matched nextEq selected
    split at ok
    · cases ok
    rename_i total totalOk
    split at ok
    · cases ok; simp
    split at ok
    · cases ok
    rename_i t credited
    split at ok
    · cases ok
    rename_i result passed
    cases ok
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by
      simp [getCurrentEpoch, (frame_applyPendingDeposit credited).slot]
    have ih := funding_pass_selected indices delay (deposits := rest) passed
      ((applyPendingDeposit_kept credited).1 matched) (epoch ▸ nextEq)
      (fun i hi => funding_deposit_selection near credited i (selected i hi))
    have spent := (Uint64.addChecked_ok_iff.mp
      (mapError_ok_iff.mp (liftAccessor_ok.mp totalOk))).2
    have credit := (funding_selected_credit s t indices).trans
      (deposit_credit_bound s t matched deposit credited).2
    have triangle : (∑ i ∈ indices,
        (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i)) ≤
        (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
        ∑ i ∈ indices,
          (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, t⟩ i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      omega
    change (∑ i ∈ indices,
      (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
        processed.toNat ≤ result.1.processed.toNat
    omega

/-- The pending deposits credit the selected validators within the starting carry and `cap`. -/
private theorem funding_pending_selected_le {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (delay : .pq ≤ fork → config.WithdrawalDelayPositive)
    -- The pending deposits pass succeeds from `s` with `t`.
    (ok : processPendingDeposits config checks s electra = .ok t)
    -- Each validator of `s` has one balance.
    (matched : BalancesMatch s)
    -- A set of selected registry positions.
    (indices : Finset Nat)
    -- No selected validator is withdrawable yet: each becomes so after the current epoch.
    (selected : ∀ i ∈ indices, ∀ v, s.validators.data[i]? = some v →
      (getCurrentEpoch s).toNat < v.withdrawableEpoch.toNat)
    -- A bound `cap` on the churn that the deposits read.
    (cap : Nat)
      -- The deposit churn at `s`, when it is computed, is at most `cap`.
      (capOk : ∀ churn, depositChurnLimitAtFork config s = .ok churn → churn.toNat ≤ cap) :
    -- The selected balance rises and the carry after are at most the carry before plus `cap`.
    (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
      (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + cap := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, passed,
    _, balances, budget⟩ := funding_deposit_spending_churn electra ok
  have churnCap := capOk churn churnOk
  have nextEq := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  have used := funding_pass_selected indices delay passed matched
    (by simp only [UInt64.toNat_one] at nextEq; omega) (by
    intro i member v found
    have bound := selected i member v found
    rw [UInt64.lt_iff_toNat_lt]
    simp only [UInt64.toNat_one] at nextEq
    omega)
  have same : ∀ i, actualBalanceAt ⟨fork, t⟩ i =
      actualBalanceAt ⟨fork, pass.1.state⟩ i := by
    intro i
    simp only [actualBalanceAt, balances]
  simp only [same, UInt64.toNat_zero, Nat.add_zero] at *
  omega

/-- The capacity bound of the pending deposits, with any bound `cap` on the churn they read. -/
private theorem funding_pending_capacity_le {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (delay : .pq ≤ fork → config.WithdrawalDelayPositive)
    -- The pending deposits pass succeeds from `s` with `t`.
    (ok : processPendingDeposits config checks s electra = .ok t)
    -- Each validator of `s` has one balance.
    (matched : BalancesMatch s)
    -- A bound `cap` on the churn that the deposits read.
    (cap : Nat)
      -- The deposit churn at `s`, when it is computed, is at most `cap`.
      (capOk : ∀ churn, depositChurnLimitAtFork config s = .ok churn → churn.toNat ≤ cap) :
    -- The sum runs over the registry positions of `t`.
    (∑ i ∈ Finset.range t.validators.data.size,
      -- A validator of `s` withdrawable at the current epoch adds nothing.
      if (s.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      -- Any other position, a new one included, adds the rise of its balance.
      else actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) +
      -- With the carry after, the sum is at most the carry before plus `cap`.
      (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + cap := by
  let selected := (Finset.range t.validators.data.size).filter fun i =>
    ¬ (s.validators.data[i]?.map (fun v =>
      decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false
  have bound := funding_pending_selected_le electra delay ok matched selected (by
    intro i member v found
    have chosen := (Finset.mem_filter.mp member).2
    simp only [found, Option.map_some, Option.getD_some, Bool.not_eq_true,
      decide_eq_false_iff_not, not_le] at chosen
    exact chosen) cap capOk
  simpa only [selected, Finset.sum_filter, ite_not] using bound

private theorem funding_pending_capacity {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Whether the deposit cap covers the Gloas activation cap, as it must from Gloas on.
    {gloas : Bool} (flag : gloas = false → fork < .glamsterdam)
    (delay : .pq ≤ fork → config.WithdrawalDelayPositive)
    -- The pending deposits pass succeeds from `s` with `t`.
    (ok : processPendingDeposits config checks s electra = .ok t)
    -- Each validator of `s` has one balance.
    (matched : BalancesMatch s) :
    -- The sum runs over the registry positions of `t`.
    (∑ i ∈ Finset.range t.validators.data.size,
      -- A validator of `s` withdrawable at the current epoch adds nothing.
      if (s.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      -- Any other position, a new one included, adds the rise of its balance.
      else actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) +
      -- With the carry after, the sum is at most the carry before plus the deposit cap.
      (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + Apriori.depositCapFor config gloas :=
  funding_pending_capacity_le electra delay ok matched _
    (fun _ churnOk => Apriori.depositChurnLimitAtFork_le_depositCapFor flag churnOk)

/-- Assignment charges and remaining resources consume one initial pot and deposit allowance. -/
theorem _root_.EthLib.Consensus.Run.unassigned_assignment_resources
    -- The genesis state, a shared state and the head.
    {g x u : ForkedBeaconState preset}
    -- A run from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run from `x` to `u`.
    (head : Run config checks x u)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances and the activation balance are multiples of the increment.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The fork of `x` is Electra or later.
    (electra : .pectra ≤ x.fork)
    -- Whether the deposit cap covers the Gloas activation cap.
    (gloas : Bool)
    -- The flag is set when the window reaches Gloas.
    (flag : gloas = false → u.fork < .glamsterdam)
    (delay : .pq ≤ u.fork → config.WithdrawalDelayPositive) :
    -- A candidate is a position with no activation epoch at `x`, or past the registry of `x`.
    let candidate := fun i : Nat =>
      (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
        FAR_FUTURE_EPOCH
    -- A position is assigned when it has an activation epoch at `u`.
    let assigned := fun i : Nat =>
      (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
        FAR_FUTURE_EPOCH
    let ordered := fun i : Nat =>
      (u.state.validators.data[i]?).all fun v =>
        decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed
    -- The value of a validator is the larger of its effective balance and its capped balance.
    let value := fun (s : ForkedBeaconState preset) (i : Nat) =>
      ((s.state.validators.data[i]?).map fun v =>
        max v.effectiveBalance.toNat
          -- The balance is capped at the largest effective balance of the validator at its fork.
          (min ((s.state.balances.data[i]?.map UInt64.toNat).getD 0)
            (maxEffectiveBalanceAtFork preset s.fork v).toNat)).getD 0
    -- Each candidate assigned at `u` is charged the largest effective balance before Electra.
    preset.MAX_EFFECTIVE_BALANCE.toNat *
        ((Finset.range u.state.validators.data.size).filter fun i =>
          candidate i ∧ assigned i ∧ ordered i).card +
      -- Each candidate still unassigned at `u` adds its value at `u`.
      (∑ i ∈ Finset.range u.state.validators.data.size,
        if candidate i ∧ ¬ assigned i ∧ ordered i then value u i else 0) +
      -- From Electra, the deposit carry at `u` is added.
      ((if h : .pectra ≤ u.fork then
        (u.state.depositBalanceToConsume h).toNat else 0) : Nat) ≤
      -- The bound counts the value at `x` of each candidate.
      (∑ i ∈ Finset.range x.state.validators.data.size,
        if candidate i then value x i else 0) +
      -- It adds the deposit carry at `x`.
      (x.state.depositBalanceToConsume electra).toNat +
      -- It adds the deposit cap for each epoch from that of `x` to that of `u`, both included.
      Apriori.depositCapFor config gloas *
        ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1) := by
  apply shared.unassigned_assignment_resources_of_pending_law genesis head caps aligned electra
  · intro f a b e within ok matched
    simpa only [actualBalanceAt] using funding_pending_capacity e
      (fun unflagged => Nat.lt_of_le_of_lt within (flag unflagged))
      (fun reached => delay (Nat.le_trans reached within)) ok matched
  · intro f a b engine block before ok
    exact depositCarry_processBlock ok

/-- Unspent deposit capacity retained across post-Electra operations. -/
def fundingCarry (x : ForkedBeaconState preset) : Nat :=
  if h : .pectra ≤ x.fork then (x.state.depositBalanceToConsume h).toNat else 0

/-- Post-Electra deposit balance gains, excluding validators already withdrawable. -/
def funding_deposit_credit (e : BalanceEvent preset) : Nat :=
  if e.source = .deposits ∧ .pectra ≤ e.before.fork then
    ∑ i ∈ Finset.range e.after.state.validators.data.size,
      if (e.before.state.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
          false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i
  else 0

private theorem funding_upgrade_credit {s : ForkedBeaconState preset}
    {events : List (BalanceEvent preset)}
    (ok : upgradeBalanceReplay (config := config) (checks := checks) s = .ok events) :
    (events.map funding_deposit_credit).sum = 0 := by
  apply List.sum_eq_zero
  intro n member
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
  simp [funding_deposit_credit, upgradeBalanceReplay_crossing ok e mem]

def funding_no_deposits (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, e.source = .deposits → .pectra ≤ e.before.fork → e.creditLimit = 0

private theorem funding_carry_events {fork : Fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : funding_no_deposits pre.2)
    (ok : carryBalance action pre = .ok post) : funding_no_deposits post.2 := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, rfl⟩ := ok
  exact initial

private theorem funding_record_events {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : funding_no_deposits pre.2)
    (zero : ∀ credit debit, limits pre.1 = .ok (credit, debit) →
      source = .deposits → .pectra ≤ fork → credit = 0)
    (ok : recordBalance source limits action pre = .ok post) : funding_no_deposits post.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limitOk, _, _, rfl⟩ := ok
  intro e member sourceEq electra
  rcases List.mem_append.mp member with old | new
  · exact initial e old sourceEq electra
  · obtain rfl := List.mem_singleton.mp new
    exact zero credit debit limitOk sourceEq electra

/-- Before Gloas, the deposit events of a block from Electra carry no credit. -/
theorem funding_block_events {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : funding_no_deposits post.2 := by
  have ordinary {pre post : BalanceReplay preset fork} {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (notDeposit : source ≠ .deposits) (initial : funding_no_deposits pre.2)
      (ok : recordBalance source limits action pre = .ok post) : funding_no_deposits post.2 :=
    funding_record_events initial (fun _ _ _ eq _ => False.elim (notDeposit eq)) ok
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp ok
  have headedZero := funding_carry_events (by simp [funding_no_deposits]) headedOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at rest
    obtain ⟨executed, executedOk, rest⟩ := bind_ok_iff.mp rest
    have executedZero := ordinary (by decide : BalanceSource.withdrawals ≠ .deposits)
      headedZero executedOk
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at rest
    have executedZero := headedZero
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoZero := funding_carry_events executedZero randaoOk
    have votedZero := funding_carry_events randaoZero votedOk
    have proposedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .deposits) h ok)
      votedZero proposedOk
    have attestedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .deposits) h ok)
      proposedZero attestedOk
    have rewardedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.rewards ≠ .deposits) h ok)
      attestedZero rewardedOk
    have depositedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
      (fun pre dep post h ok => funding_record_events h (by
        intro credit debit limitOk _ electra
        have notEarly : ¬ fork < .pectra := Nat.not_lt.mpr electra
        have eq := congrArg Prod.fst (Except.ok.inj limitOk)
        simpa only [notEarly, ↓reduceIte] using eq.symm) ok)
      rewardedZero depositOk
    have exitedZero := funding_carry_events depositedZero exitOk
    have changedZero := funding_carry_events exitedZero changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have depositsZero := funding_carry_events changedZero depositRequestOk
      have withdrawalsZero := funding_carry_events depositsZero withdrawalOk
      have requestedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
        (fun _ _ _ h ok => ordinary (by decide : BalanceSource.excess ≠ .deposits) h ok)
        withdrawalsZero consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedZero := changedZero
    all_goals
      split at rest
      · exact ordinary (by decide : BalanceSource.sync ≠ .deposits) requestedZero rest
      · cases rest; exact requestedZero

/-- From Gloas, the deposit events of a block carry no credit. -/
theorem funding_block_events_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : funding_no_deposits post.2 := by
  have ordinary {pre post : BalanceReplay preset fork} {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (notDeposit : source ≠ .deposits) (initial : funding_no_deposits pre.2)
      (ok : recordBalance source limits action pre = .ok post) : funding_no_deposits post.2 :=
    funding_record_events initial (fun _ _ _ eq _ => False.elim (notDeposit eq)) ok
  unfold gloasBlockBalanceReplay at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted, votedOk,
    proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, exited, exitOk, changed,
    changedOk, witnessed, witnessedOk, ok⟩ := ok
  -- The parent records only events of the excess source.
  have paidZero : funding_no_deposits paid.2 := fun event member selected =>
    ((parentBalanceReplay_sources paidOk event member).elim (by simp) fun excess =>
      absurd (excess.symm.trans selected) (by decide))
  have headedZero := funding_carry_events paidZero headedOk
  have executedZero := ordinary (by decide : BalanceSource.withdrawals ≠ .deposits)
    headedZero executedOk
  have randaoZero := funding_carry_events executedZero randaoOk
  have votedZero : funding_no_deposits voted.2 := by
    split at votedOk
    · exact funding_carry_events randaoZero votedOk
    · cases votedOk; exact randaoZero
  have proposedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .deposits) h ok)
    votedZero proposedOk
  have attestedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .deposits) h ok)
    proposedZero attestedOk
  have rewardedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.rewards ≠ .deposits) h ok)
    attestedZero rewardedOk
  have exitedZero := funding_carry_events rewardedZero exitOk
  have changedZero := funding_carry_events exitedZero changedOk
  have witnessedZero := funding_carry_events changedZero witnessedOk
  -- From PQ there is no sync aggregate, so the replay ends there.
  split at ok
  · exact ordinary (by decide : BalanceSource.sync ≠ .deposits) witnessedZero ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact witnessedZero

private theorem funding_no_deposit_credit {events : List (BalanceEvent preset)}
    (bounded : EventsBounded events) (zero : funding_no_deposits events) :
    (events.map funding_deposit_credit).sum = 0 := by
  apply List.sum_eq_zero
  intro amount member
  obtain ⟨event, inside, rfl⟩ := List.mem_map.mp member
  unfold funding_deposit_credit
  split
  · rename_i selected
    have credits := (bounded event inside).1
    rw [zero event inside selected.1 selected.2] at credits
    apply Finset.sum_eq_zero
    intro i member
    split
    · rfl
    · have point : actualBalanceAt event.after i - actualBalanceAt event.before i ≤
          event.credits := by
        by_cases within : i < event.after.state.balances.data.size
        · unfold BalanceEvent.credits
          exact Finset.single_le_sum
            (f := fun j => actualBalanceAt event.after j - actualBalanceAt event.before j)
            (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr within)
        · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt within)]
      omega
  · rfl

private theorem funding_block_credit {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : (post.2.map funding_deposit_credit).sum = 0 :=
  funding_no_deposit_credit (blockBalanceReplay_bounded early engine block matched ok)
    (funding_block_events early engine block ok)

private theorem funding_block_credit_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : (post.2.map funding_deposit_credit).sum = 0 :=
  funding_no_deposit_credit (gloasBlockBalanceReplay_bounded gloas engine block matched ok)
    (funding_block_events_gloas gloas engine block ok)

private theorem funding_rewards_events {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : funding_no_deposits pre.2)
    (ok : replayRewards (config := config) pre = .ok post) : funding_no_deposits post.2 :=
  replayRewards_induction (fun pre => funding_no_deposits pre.2)
    (fun prior ok => funding_record_events prior (fun _ _ _ eq _ => by cases eq) ok)
    (fun penalty prior ok => funding_record_events prior
      (fun _ _ _ eq _ => by rcases penalty with rfl | rfl <;> cases eq) ok) initial ok

/-- Before Electra, the epoch replay records no deposit credit.

The replay trace carries the absence of deposit events, one replay step at a time. -/
private theorem funding_epoch_early {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .pectra) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    (post.2.map funding_deposit_credit).sum = 0 := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le.mpr early
  have noDeposits : funding_no_deposits post.2 := by
    refine (epochBalanceReplay_trace ok).transport
      (fun a b : BalanceReplay preset fork => funding_no_deposits a.2 → funding_no_deposits b.2)
      (fun _ => id) (fun one two held => two (one held)) ?_ (by simp [funding_no_deposits])
    intro k member pre after step held
    cases k <;> simp only [epochReplayAction, notElectra, ↓reduceDIte] at step
    case justification | registry => exact funding_carry_events held step
    case inactivity | eth1Reset =>
      split at step
      · exact funding_carry_events held step
      · cases step; exact held
    case rewards => exact funding_rewards_events held step
    case slashings => exact funding_record_events held (by intro _ _ _ eq; cases eq) step
    case pendingDeposits | pendingConsolidations => cases step; exact held
    all_goals simp [EpochStage.prefixStages] at member
  exact funding_no_deposit_credit
    (epochBalanceReplay_bounded matched (BeaconState.RegistryWithinLimit.indexable
      (s.validators.size_le (Nat.lt_trans early (by decide)))) ok) noDeposits

/-- The stages before the payments, and the events of their replay. -/
theorem funding_epoch_site {fork : Fork} {s t : BeaconState preset fork}
    -- The stages before the payments succeed from `s` with `t`.
    (ok : epochBeforePayments config checks s = .ok t)
    {events : List (BalanceEvent preset)}
    -- The epoch replay from `s` ends at `t` and records `events`.
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events)) :
    -- The six stages before the pending deposits run from `s` to `reset`, with their replay.
    ∃ (reset deposited : BeaconState preset fork) (epoch : ReplayedPrefix config checks s reset),
      -- The pending deposits stage takes `reset` to `deposited`.
      EpochStage.Edge config checks .pendingDeposits reset deposited ∧
      -- The pending consolidations stage takes `deposited` to `t`.
      EpochStage.Edge config checks .pendingConsolidations deposited t ∧
      -- The events start with those of the rewards replay.
      events = epoch.recorded ++
        -- The slashings event follows, with the limit computed before the slashings.
        [{ source := .slashings
           before := ⟨fork, epoch.registered⟩
           after := ⟨fork, epoch.slashed⟩
           creditLimit := 0
           debitLimit := epoch.limit }] ++
        -- From Electra, the pending deposits and consolidations events end the list.
        if electra : .pectra ≤ fork then
          [{ source := .deposits
             before := ⟨fork, reset⟩
             after := ⟨fork, deposited⟩
             creditLimit := consumedDeposits reset deposited electra
             debitLimit := 0 },
          { source := .consolidations
            before := ⟨fork, deposited⟩
            after := ⟨fork, t⟩
            creditLimit := consumedConsolidations deposited t electra
            debitLimit := consumedConsolidations deposited t electra }]
        else [] := by
  have trace :=
    EpochTrace.run_ok_iff.mp ((epochBeforePayments_eq_run config checks s).symm.trans ok)
  change EpochTrace _ ([.justification, .inactivity, .rewards, .registry, .slashings,
    .eth1Reset] ++ [.pendingDeposits, .pendingConsolidations]) s t at trace
  obtain ⟨reset, head, tail⟩ := EpochTrace.append_iff.mp trace
  obtain ⟨stages⟩ := EpochPrefix.of_trace head
  obtain ⟨epoch⟩ := stages.replayed
  cases tail; rename_i deposited depositedOk tail
  cases tail; rename_i consolidatedOk tail
  cases tail
  replace depositedOk := EpochStage.action_cases.mp depositedOk
  replace consolidatedOk := EpochStage.action_cases.mp consolidatedOk
  refine ⟨reset, deposited, epoch, depositedOk, consolidatedOk, ?_⟩
  have slashReplay : epochReplayAction (config := config) (checks := checks) .slashings
      (epoch.registered, epoch.recorded) = .ok
        (epoch.slashed, epoch.recorded ++
          [⟨.slashings, ⟨fork, epoch.registered⟩, ⟨fork, epoch.slashed⟩, 0, epoch.limit⟩]) := by
    simp [epochReplayAction, recordBalance, epoch.limitOk, epoch.slashedOk, bind, Except.bind,
      pure, Except.pure]
  simp only [epochBalanceReplay, EpochTrace.run, EpochStage.prefixStages, List.foldlM_cons,
    List.foldlM_nil, epochReplayAction_carried (by simp) epoch.justifiedOk,
    epochReplayAction_carried (by simp) epoch.scoredOk,
    show epochReplayAction (config := config) (checks := checks) .rewards (epoch.scored, []) =
      .ok (epoch.rewarded, epoch.recorded) from epoch.replay,
    epochReplayAction_carried (k := .registry) (by simp) epoch.registeredOk, slashReplay,
    epochReplayAction_carried (by simp) epoch.resetOk, bind, Except.bind] at replayed
  simp only [EpochStage.Edge] at depositedOk consolidatedOk
  by_cases electra : .pectra ≤ fork
  · simp only [electra, ↓reduceDIte] at depositedOk consolidatedOk ⊢
    simp only [epochReplayAction, electra, ↓reduceDIte, depositedOk, consolidatedOk, bind,
      Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replayed
    rw [← replayed.2]
    simp
  · simp only [electra, ↓reduceDIte] at depositedOk consolidatedOk ⊢
    subst depositedOk consolidatedOk
    simp only [epochReplayAction, electra, ↓reduceDIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at replayed
    simp [← replayed.2]

/-- From Electra, the six stages before the pending deposits keep the deposit carry.

After the justification they are mutator frames, so the reset keeps the balances matched. -/
theorem funding_epoch_prefix {fork : Fork} {s reset : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (epoch : EpochPrefix config checks s reset) (matched : BalancesMatch s) :
    reset.depositBalanceToConsume = s.depositBalanceToConsume ∧
      MutatorFrame epoch.justified reset ∧ BalancesMatch reset := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have carry : reset.depositBalanceToConsume = s.depositBalanceToConsume :=
    epoch.trace.transport (fun a b => b.depositBalanceToConsume = a.depositBalanceToConsume)
      (fun _ => rfl) (by intro _ _ _ one two; exact two.trans one)
      (fun _ member _ _ computed => (EpochStage.action_cases.mp computed).depositCarry
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact nofun))
  have scoredOk := epoch.scoredOk
  have resetOk := epoch.resetOk
  simp only [EpochStage.Edge, altair, ↓reduceDIte] at scoredOk resetOk
  -- The reset of the deposit votes runs only before Heze; from Heze it keeps the state.
  have resetFrame : MutatorFrame epoch.slashed reset := by
    split at resetOk
    · exact frame_processEth1DataReset resetOk
    · exact Eq.mpr (congrArg (MutatorFrame epoch.slashed) resetOk.symm) (MutatorFrame.refl _)
  have frame := (frame_processInactivityUpdates scoredOk).trans <|
    (frame_processRewardsAndPenalties epoch.rewardedOk).trans <|
    (frame_processRegistryUpdates epoch.registeredOk).trans <|
    (frame_processSlashings epoch.slashedOk).trans resetFrame
  exact ⟨carry, frame, frame.balancesMatch <| balancesMatch_of_sameSizes
    (sameSizes_processJustificationAndFinalization epoch.justifiedOk) matched⟩

/-- Up to the payments, an epoch's deposit credits plus its final carry stay within a bound. -/
private theorem funding_epoch_capacity_le {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (delay : .pq ≤ fork → config.WithdrawalDelayPositive)
    -- The stages before the payments succeed from `s` with `t`.
    (ok : epochBeforePayments config checks s = .ok t)
    {events : List (BalanceEvent preset)}
    -- The epoch replay from `s` ends at `t` and records `events`.
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events))
    -- Each validator of `s` has one balance.
    (matched : BalancesMatch s)
    -- Any bound `cap` on the churn read by the pending deposits.
    (cap : Nat)
    -- The pending deposits read it after the six stages before them, and it is at most `cap`.
    (capOk : ∀ (reset : BeaconState preset fork) churn,
      EpochTrace (EpochStage.action config checks)
        [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] s reset →
      depositChurnLimitAtFork config reset = .ok churn → churn.toNat ≤ cap) :
    -- The deposit credits and the carry at `t` are at most the starting carry plus `cap`.
    (events.map funding_deposit_credit).sum + (t.depositBalanceToConsume electra).toNat ≤
      (s.depositBalanceToConsume electra).toNat + cap := by
  obtain ⟨reset, deposited, epoch, depositedOk, consolidatedOk, equal⟩ :=
    funding_epoch_site ok replayed
  obtain ⟨carry, -, resetMatch⟩ := funding_epoch_prefix electra epoch.toEpochPrefix matched
  simp only [EpochStage.Edge, electra, ↓reduceDIte] at depositedOk consolidatedOk
  have rewardsZero := funding_rewards_events (by simp [funding_no_deposits]) epoch.replay
  have rewardsBound := replayRewards_bounded (by simp [EventsBounded]) epoch.replay
  have rewardsSum := funding_no_deposit_credit rewardsBound rewardsZero
  have bound := funding_pending_capacity_le electra delay depositedOk resetMatch cap
    (fun churn churnOk => capOk reset churn epoch.trace churnOk)
  rw [equal]
  simp only [List.map_append, List.sum_append, rewardsSum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, funding_deposit_credit, electra, ↓reduceDIte, reduceCtorEq,
    false_and, and_self, ↓reduceIte, Nat.zero_add, Nat.add_zero]
  rw [depositCarryLaws.processPendingConsolidations consolidatedOk]
  rw [carry] at bound
  exact bound

/-- The epoch is cut after the stages before the payments.

The later stages keep the deposit balance. -/
private theorem funding_epoch_result {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t) :
    ∃ middle, epochBeforePayments config checks s = .ok middle ∧
      t.depositBalanceToConsume = middle.depositBalanceToConsume := by
  have trace := processEpoch_trace ok
  change EpochTrace _ (EpochStage.prefixStages ++ (EpochStage.middleStages ++
    EpochStage.tailStages)) _ _ at trace
  obtain ⟨middle, head, tail⟩ := EpochTrace.append_iff.mp trace
  refine ⟨middle, (epochBeforePayments_eq_run config checks s).trans
    (EpochTrace.run_ok_iff.mpr head), ?_⟩
  refine tail.transport
    (fun a b : BeaconState preset fork => b.depositBalanceToConsume = a.depositBalanceToConsume)
    (fun _ => rfl) (fun one two => two.trans one) ?_
  intro k member a b computed
  exact (EpochStage.action_cases.mp computed).depositCarry (by
    rintro rfl
    simp [EpochStage.middleStages, EpochStage.tailStages] at member)

/-- A step spends at most the carry plus a rate per epoch it enters. -/
private theorem funding_step_capacity_rate {x y : ForkedBeaconState preset}
    -- A step from `x` to `y`.
    (step : Step config checks x y)
    -- Each validator of `x` has one balance.
    (matched : BalancesMatch x.state)
    (delay : .pq ≤ x.fork → config.WithdrawalDelayPositive)
    {events : List (BalanceEvent preset)}
    -- The step records the events `events`.
    (replayed : step.balanceEvents = .ok events)
    -- A rate of churn per epoch.
    (rate : Nat → Nat)
    -- The deposit churn read six stages into the epoch of `x` is at most the rate of that epoch.
    (capOk : ∀ (cached reset : BeaconState preset x.fork) churn,
      cached.validators = x.state.validators → cached.slot = x.state.slot →
      EpochTrace (EpochStage.action config checks)
        [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] cached reset →
      depositChurnLimitAtFork config reset = .ok churn →
      churn.toNat ≤ rate (getCurrentEpoch x.state).toNat) :
    -- The carry at `y` and the deposit credits of the step are at most a bound.
    fundingCarry y + (events.map funding_deposit_credit).sum ≤
      -- It is the carry at `x` and the rate of each epoch from that of `x` to before that of `y`.
      fundingCarry x + ∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat -
        (getCurrentEpoch x.state).toNat), rate ((getCurrentEpoch x.state).toNat + k) := by
  cases step with
  | @block fork _ _ engine signed due ok =>
    have zero : (events.map funding_deposit_credit).sum = 0 := by
      by_cases before : fork < .glamsterdam
      · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        obtain ⟨added, replay⟩ := blockBalanceReplay_result _ _ before engine signed.message
          blockRun.processedOk
        have zero := funding_block_credit before engine signed.message matched replay
        simp only [Step.balanceEvents, before, ↓reduceDIte, replay,
          bind, Except.bind, pure, Except.pure, Except.ok.injEq] at replayed
        subst events
        exact zero
      · exact funding_block_credit_gloas (Nat.le_of_not_lt before) engine signed.message matched
          (Step.balanceEvents_block_gloas (Nat.le_of_not_lt before) replayed)
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    rw [zero]
    have kept := depositCarry_processBlock blockRun.processedOk
    simp only [fundingCarry, kept]
    omega
  -- The only step that changes the carry processes the epoch of its input.
  | slot ok =>
    obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
    have crossingZero := funding_upgrade_credit crossingOk
    have carryUpgrade := depositCarry_processUpgrades upgrades
    have slotUpgrade := processUpgrades_slot upgrades
    obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
    have nextOk := run.liftedNextOk
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    have cachedMatch := (frame_processSlot run.cachedOk).balancesMatch matched
    have cachedCarry : run.cached.depositBalanceToConsume = x.state.depositBalanceToConsume :=
      cachedEq ▸ rfl
    have cachedValidators : run.cached.validators = x.state.validators :=
      cachedEq ▸ rfl
    have cachedSlot : run.cached.slot = x.state.slot :=
      cachedEq ▸ rfl
    have sum := run.next_toNat
    have sameCarry : fundingCarry y = fundingCarry ⟨x.fork, run.epoched⟩ := by
      change fundingCarry y = fundingCarry ⟨x.fork, advanced⟩ at carryUpgrade
      rw [carryUpgrade]
      subst advanced
      rfl
    obtain ⟨last, epochOk⟩ | ⟨last, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨middle, updated, added, replay, _⟩ :=
        epochBalanceReplay_result run.cached run.epoched epochOk
      simp only [Step.balanceEvents, run.cachedOk, nextOk, last, ↓reduceIte,
        replay, advanceOk, crossingOk, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at replayed
      subst events
      rw [List.map_append, List.sum_append, crossingZero, Nat.add_zero, sameCarry]
      have epochDiff : (getCurrentEpoch y.state).toNat -
          (getCurrentEpoch x.state).toNat = 1 := by
        have epochs := nextSlot_epoch_of_boundary sum last
        rw [getCurrentEpoch_toNat, slotUpgrade]
        subst advanced
        dsimp only [AdvanceSlotRun.result] at *
        rw [getCurrentEpoch_toNat]
        omega
      rw [epochDiff, Finset.sum_range_one, Nat.add_zero]
      by_cases electra : .pectra ≤ x.fork
      · obtain ⟨site, siteOk, kept⟩ := funding_epoch_result epochOk
        obtain ⟨siteEvents, siteReplay⟩ := epochBalanceReplay_before siteOk
        have equal := Except.ok.inj (siteReplay.symm.trans replay)
        cases equal
        have bound := funding_epoch_capacity_le electra delay siteOk siteReplay
          cachedMatch _
          (fun reset churn trace churnOk =>
            capOk run.cached reset churn cachedValidators cachedSlot trace churnOk)
        simpa only [fundingCarry, electra, ↓reduceDIte, kept, cachedCarry,
          Nat.add_comm] using bound
      · have zero := funding_epoch_early (Nat.lt_of_not_le electra) cachedMatch replay
        simp only [fundingCarry, electra, ↓reduceDIte, zero, Nat.zero_add]
        exact Nat.zero_le _
    · simp only [Step.balanceEvents, run.cachedOk, nextOk, last, ↓reduceIte,
        advanceOk, crossingOk, bind, Except.bind, pure, Except.pure,
        List.nil_append, Except.ok.injEq] at replayed
      subst events
      rw [crossingZero, sameCarry, same]
      simp only [fundingCarry, cachedCarry]
      omega

/-- A potential grows along a run by at most a rate per epoch entered plus the event credits. -/
private theorem funding_run_bound_rate
    -- A potential, the spent and gained parts of an event, and a rate per epoch.
    (potential : ForkedBeaconState preset → Nat)
    (spent gained : BalanceEvent preset → Nat) (rate : Nat → Nat)
    -- The states at the start and the end of the run.
    {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The window ends with the epoch `high + 1`, and the run ends within it.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The run records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- Each step from `a` to `b`, after a run from `x` to `a`, meets a bound.
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      -- The step may use that it is in the run and ends at a fork at most that of `y`.
      ∀ (step : Step config checks a b), tail.Contains step → b.fork ≤ y.fork →
      -- It may use that it ends by the epoch `high + 1`; it records `added`.
      (getCurrentEpoch b.state).toNat ≤ high + 1 → ∀ added, step.balanceEvents = .ok added →
      -- Its potential after plus the spent part is at most its potential before, rates and gains.
      potential b + (added.map spent).sum ≤ potential a +
        -- It is charged `rate e` once for each epoch `e` from that of `a` to before that of `b`.
        (∑ k ∈ Finset.range ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat),
          rate ((getCurrentEpoch a.state).toNat + k)) + (added.map gained).sum) :
    -- The potential at `y` plus the spent part is at most that at `x`, rates and gains.
    potential y + (events.map spent).sum ≤ potential x +
      -- The run is charged `rate e` for each epoch `e` from that of `x` to before that of `y`.
      (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
        rate ((getCurrentEpoch x.state).toNat + k)) + (events.map gained).sum := by
  induction tail generalizing events with
  | nil => cases replayed; simp
  | @snoc middle last pre step ih =>
    have beforeFork : middle.fork ≤ last.fork := step.chainStep.fork_le
    have beforeEpoch := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have within := beforeEpoch.trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [within, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    have previous := ih within prior priorOk
      (fun before inner member fork => stepBound before inner (.earlier member step)
        (Nat.le_trans fork beforeFork))
    have latest := stepBound pre step (.last pre step) (Nat.le_refl _) endEpoch added addedOk
    have start : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch middle.state).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have count : (getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat =
        ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) +
        ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) := by omega
    have shift : ∀ k, (getCurrentEpoch x.state).toNat +
        ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat + k) =
        (getCurrentEpoch middle.state).toNat + k := by omega
    rw [count, Finset.sum_range_add, List.map_append, List.sum_append, List.map_append,
      List.sum_append]
    simp only [shift]
    omega

/-- A potential grows along a run by at most the deposit cap per epoch plus the event credits. -/
theorem funding_run_bound_of
    -- A potential, and the spent and gained parts of an event.
    (potential : ForkedBeaconState preset → Nat)
    (spent gained : BalanceEvent preset → Nat) {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- Whether the deposit cap covers the Gloas activation cap, as it must from Gloas on.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The window ends with the epoch `high + 1`, and the run ends within it.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The run records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- Each step from `a` to `b`, after a run from `x` to `a`, meets a bound.
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      -- The step may use that the flag is set if it ends at Gloas or later.
      ∀ (step : Step config checks a b), (gloas = false → b.fork < .glamsterdam) →
      b.fork ≤ y.fork → (getCurrentEpoch b.state).toNat ≤ high + 1 →
      -- It may use that it ends within the window, by the epoch `high + 1`; it records `added`.
      ∀ added, step.balanceEvents = .ok added →
      -- Its potential after plus the spent part is at most its potential before, caps and gains.
      potential b + (added.map spent).sum ≤ potential a +
        -- It is charged the deposit cap for each epoch from that of `a` to before that of `b`.
        ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) *
          Apriori.depositCapFor config gloas + (added.map gained).sum) :
    -- The potential at `y` plus the spent part is at most that at `x`, caps and gains.
    potential y + (events.map spent).sum ≤ potential x +
      -- The run is charged the deposit cap for each epoch from that of `x` to before that of `y`.
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        Apriori.depositCapFor config gloas + (events.map gained).sum := by
  have bound := funding_run_bound_rate potential spent gained
    (fun _ => Apriori.depositCapFor config gloas) tail high endEpoch
    events replayed (fun pre step _ fork within added ok => by
      simpa using stepBound pre step (fun off => Nat.lt_of_le_of_lt fork (flag off)) fork within
        added ok)
  simpa using bound

/-- A potential grows along a run by at most the churn per epoch plus the event credits. -/
theorem funding_run_bound
    -- A potential, and the spent and gained parts of an event.
    (potential : ForkedBeaconState preset → Nat)
    (spent gained : BalanceEvent preset → Nat) {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- Whether the deposit cap covers the Gloas activation cap, as it must from Gloas on.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- The window ends with the epoch `high + 1`, and the run ends within it.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The run records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- Each step from `a` to `b`, after a run from `x` to `a`, meets a bound.
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      -- The step may use that the flag is set if it ends at Gloas or later.
      ∀ (step : Step config checks a b), (gloas = false → b.fork < .glamsterdam) →
      -- The step records `added`.
      b.fork ≤ y.fork → ∀ added, step.balanceEvents = .ok added →
      -- It bounds the potential after it, plus the spent part of its events.
      potential b + (added.map spent).sum ≤ potential a +
        -- The bound is the potential before, the cap of each epoch it enters, and the gained part.
        ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) *
          Apriori.depositCapFor config gloas + (added.map gained).sum) :
    -- The run meets the same bound, with the epochs counted from its start.
    potential y + (events.map spent).sum ≤ potential x +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        Apriori.depositCapFor config gloas + (events.map gained).sum :=
  funding_run_bound_of potential spent gained tail gloas flag high endEpoch events replayed
    (fun pre step flag reach _ added ok => stepBound pre step flag reach added ok)

/-- The deposit carry at the end of a branch plus its deposit credits stay within the rates. -/
theorem funding_deposit_run_rate {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, then a branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : .pq ≤ y.fork → config.WithdrawalDelayPositive)
    -- The window ends with the epoch `high + 1`, and the branch ends within it.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The branch records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- A rate of churn per epoch.
    (rate : Nat → Nat)
    -- The deposit churn at each branch step that starts by epoch `high + 1` is at most its rate.
    (capOk : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ step : Step config checks a b, tail.Contains step →
      a.fork ≤ y.fork → (getCurrentEpoch a.state).toNat ≤ high + 1 →
      ∀ (cached reset : BeaconState preset a.fork) churn,
        cached.validators = a.state.validators → cached.slot = a.state.slot →
        EpochTrace (EpochStage.action config checks)
          [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset]
          cached reset →
        depositChurnLimitAtFork config reset = .ok churn →
        churn.toNat ≤ rate (getCurrentEpoch a.state).toNat) :
    -- The carry at `y` and the deposit credits are at most the carry at `x` plus the rates.
    fundingCarry y + (events.map funding_deposit_credit).sum ≤ fundingCarry x +
      -- They count each epoch the branch processes, from that of `x` to before that of `y`.
      ∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
        rate ((getCurrentEpoch x.state).toNat + k) := by
  have bound := funding_run_bound_rate fundingCarry funding_deposit_credit (fun _ => 0) rate
    tail high endEpoch events replayed (fun pre step member bFork within added ok => by
      have aFork := Nat.le_trans step.chainStep.fork_le bFork
      have aEpoch := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans within
      simpa using funding_step_capacity_rate step
        (run_justified_separated (shared.append pre) genesis).1.balancesMatch
        (fun late => delay (Nat.le_trans late aFork)) ok rate
        (capOk pre step member aFork aEpoch))
  rw [show ∀ l : List (BalanceEvent preset), (l.map fun _ => 0).sum = 0 by simp,
    Nat.add_zero] at bound
  exact bound

/-- The final deposit carry of a branch plus its deposit credits stay within `rate` per epoch. -/
private theorem funding_deposit_run {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, then a branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : .pq ≤ y.fork → config.WithdrawalDelayPositive)
    -- The window ends with the epoch `high + 1`, and the branch ends within it.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The branch records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- A rate of churn per epoch.
    (rate : Nat)
    -- The deposit churn at each branch step that starts by epoch `high + 1` is at most `rate`.
    (capOk : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ step : Step config checks a b, tail.Contains step →
      a.fork ≤ y.fork → (getCurrentEpoch a.state).toNat ≤ high + 1 →
      ∀ (cached reset : BeaconState preset a.fork) churn,
        cached.validators = a.state.validators → cached.slot = a.state.slot →
        EpochTrace (EpochStage.action config checks)
          [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset]
          cached reset →
        depositChurnLimitAtFork config reset = .ok churn → churn.toNat ≤ rate) :
    -- The carry at `y` and the deposit credits are at most the carry at `x` plus a bound.
    fundingCarry y + (events.map funding_deposit_credit).sum ≤ fundingCarry x +
      -- The bound is `rate` for each epoch the branch enters.
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * rate := by
  have bound := funding_deposit_run_rate shared tail genesis delay high endEpoch events replayed
    (fun _ => rate) capOk
  simpa using bound

/-- Deposit credits outside the withdrawn-key bypass spend at most `rate` per epoch. -/
theorem funding_deposit_capacity_rate {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, then a branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : .pq ≤ y.fork → config.WithdrawalDelayPositive)
    -- The window ends with the epoch `high + 1`, and the branch ends within it.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The branch records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- A rate of churn per epoch.
    (rate : Nat)
    -- The deposit churn at each branch step that starts by epoch `high + 1` is at most `rate`.
    (capOk : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ step : Step config checks a b, tail.Contains step →
      a.fork ≤ y.fork → (getCurrentEpoch a.state).toNat ≤ high + 1 →
      ∀ (cached reset : BeaconState preset a.fork) churn,
        cached.validators = a.state.validators → cached.slot = a.state.slot →
        EpochTrace (EpochStage.action config checks)
          [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset]
          cached reset →
        depositChurnLimitAtFork config reset = .ok churn → churn.toNat ≤ rate) :
    -- The deposit credits of the events are summed.
    (events.map fun e =>
      -- An event counts if it is a deposit event from Electra.
      if e.source = .deposits ∧ .pectra ≤ e.before.fork then
        -- It adds the balance rises at positions not withdrawable at its input, new ones included.
        ∑ i ∈ Finset.range e.after.state.validators.data.size,
          if (e.before.state.validators.data[i]?.map (fun v =>
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
            false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i
      else 0).sum ≤
      -- The sum is at most the deposit balance left at `x`, from Electra.
      (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat
        -- It adds `rate` for each epoch from that of `x` to `high + 1`, both included.
        else 0) + driftHorizon x high * rate := by
  have bound := funding_deposit_run shared tail genesis delay high endEpoch events replayed rate
    capOk
  have count : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high := by unfold driftHorizon; omega
  have larger := Nat.mul_le_mul_right rate count
  change (events.map funding_deposit_credit).sum ≤ fundingCarry x + driftHorizon x high * rate
  omega

/-- Deposit credits outside the withdrawn-key bypass spend the interval's actual capacity. -/
theorem funding_deposit_capacity {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, then a branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- The window ends with the epoch `high + 1`, and the branch ends within it.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The branch records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    -- The deposit credits of the events are summed.
    (events.map fun e =>
      -- An event counts if it is a deposit event from Electra.
      if e.source = .deposits ∧ .pectra ≤ e.before.fork then
        -- It adds the balance rises at positions not withdrawable at its input, new ones included.
        ∑ i ∈ Finset.range e.after.state.validators.data.size,
          if (e.before.state.validators.data[i]?.map (fun v =>
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
            false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i
      -- The sum is at most the carry at `x` plus the churn cap of each epoch up to `high + 1`.
      else 0).sum ≤ depositWindow (config := config) x high :=
  funding_deposit_capacity_rate shared tail genesis
    (absurd · (Nat.not_le_of_lt (Nat.lt_trans early (by decide)))) high endEpoch events replayed
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
    (fun _ _ _ aFork _ _ _ _ _ _ _ churnOk =>
      depositChurnLimitAtFork_le_max (Nat.lt_of_le_of_lt aFork early) churnOk)

/-! ## The activation and exit churn

An upper envelope of the churn of EIP-7251 bounds the exit churn and the deposit churn.

The envelope holds before Gloas, and it grows with the total active balance.
-/

/-- A computed exit churn limit reads a total active balance, at every fork. -/
theorem exitChurnLimitAtFork_total_any_fork {fork : Fork} {s : BeaconState preset fork}
    {rate : Gwei}
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    ∃ total, getTotalActiveBalance s = .ok total := by
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [exitChurnLimitAtFork, gloas, ↓reduceIte] at computed
    obtain ⟨total, read, -⟩ := getExitChurnLimit_ok_iff.mp computed
    exact ⟨total, read⟩
  · simp only [exitChurnLimitAtFork, gloas, ↓reduceIte, getActivationExitChurnLimit,
      getBalanceChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, ⟨total, read, _⟩, _⟩ := computed
    exact ⟨total, read⟩

/-- Before Gloas, a computed exit churn limit reads a total active balance. -/
theorem exitChurnLimitAtFork_total {fork : Fork} {s : BeaconState preset fork} {rate : Gwei}
    (_early : fork < .glamsterdam) (computed : exitChurnLimitAtFork config s = .ok rate) :
    ∃ total, getTotalActiveBalance s = .ok total :=
  exitChurnLimitAtFork_total_any_fork computed

namespace Apriori

/-- An upper envelope `delta T` of the Electra balance churn, in Gwei, at an active stake `T`.

It rounds the stake over the churn quotient down to an increment.

It then takes the minimum if that is larger.

The balance churn of EIP-7251 takes the larger value first, and rounds after.

So `delta T` is at least that churn, and equal when the minimum is a multiple of the increment.

The minimum `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA` is a multiple in the mainnet and minimal configs. -/
def balanceChurn (preset : Preset) (config : Config) (total : Nat) : Nat :=
  max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (total / config.CHURN_LIMIT_QUOTIENT.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- The activation and exit part `activationExitChurn T` of the balance churn.

It is the activation and exit churn of EIP-7251, with `delta T` in place of the balance churn. -/
def activationExitChurn (preset : Preset) (config : Config) (total : Nat) : Nat :=
  min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat (balanceChurn preset config total)

namespace Internal

open Uint64 in
/-- Before Gloas, a state's exit churn is at most the activation and exit churn of its total. -/
theorem exit_rate_le_churn {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) {total rate : Gwei}
    (read : getTotalActiveBalance s = .ok total)
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ activationExitChurn preset config total.toNat := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  have value : rate = min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT
      (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
        (total / config.CHURN_LIMIT_QUOTIENT))) := by
    simp only [exitChurnLimitAtFork, notGloas, ↓reduceIte, getActivationExitChurnLimit, bind_ok_iff,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, balanceOk, rfl⟩ := computed
    obtain ⟨_, again, -, rfl⟩ := getBalanceChurnLimit_ok_iff.mp balanceOk
    cases read.symm.trans again
    rfl
  rw [value, UInt64.toNat_min, toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_div]
  have share := Nat.div_add_mod (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat)
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have rounded :
      max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
          (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat) -
        max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
          (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat) %
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ balanceChurn preset config total.toNat := by
    unfold balanceChurn
    rw [Nat.mul_comm (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat)]
    rcases Nat.le_total config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat) with low | high
    · rw [Nat.max_eq_right low]
      omega
    · rw [Nat.max_eq_left high]
      omega
  exact min_le_min_left _ rounded

/-- The activation and exit churn grows with the total active balance. -/
theorem exit_churn_mono {low high : Nat} (less : low ≤ high) :
    activationExitChurn preset config low ≤ activationExitChurn preset config high := by
  exact min_le_min_left _
    (max_le_max_left _ (Nat.mul_le_mul_right _
      (Nat.div_le_div_right (Nat.div_le_div_right less))))

end Internal

end Apriori

/-- The six stages before the pending deposits keep the total active balance of the epoch's input.

They start from the validators and the slot of `a`, at every fork. -/
theorem depositStages_total_eq {a : ForkedBeaconState preset}
    (cached reset : BeaconState preset a.fork)
    (validators : cached.validators = a.state.validators) (slot : cached.slot = a.state.slot)
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] cached reset) :
    getTotalActiveBalance reset = getTotalActiveBalance a.state := by
  -- The six stages keep activity at the current epoch and the effective balances.
  have kept : ActiveStep cached reset ∧ EffectiveKept cached reset ∧
      cached.validators.data.size ≤ reset.validators.data.size := by
    refine trace.transport (fun s t => ActiveStep s t ∧ EffectiveKept s t ∧
        s.validators.data.size ≤ t.validators.data.size)
      (fun s => ⟨.refl s, EffectiveKept.refl s, Nat.le_refl _⟩)
      (fun one two => ⟨one.1.trans two.1, EffectiveKept.trans one.2.1 two.2.1 one.2.2,
        one.2.2.trans two.2.2⟩) ?_
    intro k member s t computed
    have edge := EpochStage.action_cases.mp computed
    by_cases registry : k = .registry
    · subst registry
      have keeps := stepKeeps_processRegistryUpdates
        (show processRegistryUpdates config s = .ok t from edge)
      exact ⟨keeps.2, effectiveKept_registry edge, keeps.1⟩
    · have same := edge.validators_eq ⟨registry, by rintro rfl; simp at member,
        by rintro rfl; simp at member⟩
      exact ⟨ActiveStep.of_validators (congrArg (·.data) same) (edge.slot_eq),
        effectiveKept_data (congrArg (·.data) same),
        Nat.le_of_eq (congrArg (·.data.size) same).symm⟩
  have resetEpoch : getCurrentEpoch reset = getCurrentEpoch cached := by
    simp only [getCurrentEpoch, kept.1.1]
  have resetTotal := total_active_congr
    (kept.1.2.mono (getCurrentEpoch_le_activityFixedEpoch cached)) resetEpoch kept.2.1
  have cachedEpoch : getCurrentEpoch cached = getCurrentEpoch a.state := by
    simp only [getCurrentEpoch, slot]
  have cachedTotal := total_active_congr
    (ActiveKept.of_validators (congrArg (·.data) validators) _) cachedEpoch
    (effectiveKept_data (congrArg (·.data) validators))
  exact resetTotal.trans cachedTotal

/-- Before Gloas, the deposit churn is at most the activation and exit churn of the total at `a`. -/
theorem depositChurn_le_activationExitChurn {a : ForkedBeaconState preset}
    -- The fork of `a` is before Gloas.
    (aEarly : a.fork < .glamsterdam)
    -- The states before and after the six stages, and the deposit churn.
    (cached reset : BeaconState preset a.fork) {churn : Gwei}
    -- The stages start from the validators of `a`.
    (validators : cached.validators = a.state.validators)
    -- The stages start from the slot of `a`.
    (slot : cached.slot = a.state.slot)
    -- The six stages of the epoch before the pending deposits run from `cached` to `reset`.
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] cached reset)
    -- The pending deposits read the churn `churn` at `reset`.
    (churnOk : depositChurnLimitAtFork config reset = .ok churn) :
    -- The total active balance at `a` is `total`.
    ∃ total, getTotalActiveBalance a.state = .ok total ∧
      -- The churn is at most the activation and exit churn of that total.
      churn.toNat ≤ Apriori.activationExitChurn preset config total.toNat := by
  -- Before Gloas the deposit churn is the activation and exit churn.
  have notGloas : ¬ .glamsterdam ≤ a.fork := Nat.not_le_of_lt aEarly
  rw [depositChurnLimitAtFork_of_lt aEarly] at churnOk
  have exitOk : exitChurnLimitAtFork config reset = .ok churn := by
    simpa only [exitChurnLimitAtFork, notGloas, ↓reduceIte] using churnOk
  obtain ⟨total, read⟩ := DirectSafety.exitChurnLimitAtFork_total aEarly exitOk
  refine ⟨total, ?_, Apriori.Internal.exit_rate_le_churn aEarly read exitOk⟩
  rw [← depositStages_total_eq cached reset validators slot trace]
  exact read

end

end EthLib.Consensus.DirectSafety
