module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.BlockLedger

/-!
# Proofs: the slots and blocks between two epochs of a leak

The trace bound of an inactivity leak reads one validator before each epoch transition.

Between two epoch transitions, the chain runs blocks and slots that end no epoch.

- A slot that runs no epoch keeps every balance, every score and the registry.
- A block keeps each score and each effective balance of the registry before it.
- A block raises no balance of a validator that it does not credit.

The module follows the validator through any sequence of such steps.

After them the validator keeps its position, its key, its effective balance and its score.

It still has a balance, and that balance is no higher.

From Electra it also keeps whether it compounds.

Otherwise a switch to compounding leaves its balance at most the activation balance.

The steps stay within one fork.

The slot that runs an epoch transition, and an upgrade, are not among them.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- One step between two epoch transitions that credits nothing to one validator.

The validator is named by its position and by its key, given separately.

- A slot step is one slot that does not end an epoch, so it runs no epoch transition.
- A block step is a successful block that meets these conditions:
  - Its proposer sits at another position.
  - From Altair to Heze, no member that signs its sync aggregate has the key.
  - Before Heze, no deposit of the block carries the key.

A block has no deposits from Heze. -/
inductive QuietStep (config : Config) (checks : SignatureChecks) (index : Nat)
    (key : Cryptography.Bls.BLSPubkey) :
    BeaconState preset fork → BeaconState preset fork → Prop where
  -- The slot that runs an epoch transition, and an upgrade, are not among the steps.
  --
  -- A slot step is one slot that does not end an epoch, so it runs no epoch transition.
  | slot {state after : BeaconState preset fork}
      (ok : advanceSlot config checks state = .ok after)
      (inside : (state.slot + 1) % preset.SLOTS_PER_EPOCH ≠ 0) :
      QuietStep config checks index key state after
  -- A block step is a successful block whose proposer sits at another position.
  | block {state after : BeaconState preset fork} (engine : ExecutionEngine preset fork)
      (block : BeaconBlock preset fork)
      (ok : processBlock config checks engine state block = .ok after)
      (notProposer : block.proposerIndex.toNat ≠ index)
      -- From Altair to Heze no member that signs its sync aggregate has the key.
      (unsigned : ∀ altair : .altair ≤ fork ∧ fork < .pq,
        ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
          (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
          member.2 = true → member.1 ≠ key)
      -- No deposit of the block carries the key.
      --
      -- A block has no deposits from Heze.
      (undeposited : ∀ before : fork < .hegota, ∀ deposit ∈ (block.body.deposits before).data,
        deposit.data.pubkey ≠ key) :
      QuietStep config checks index key state after

/-- A slot that ends no epoch keeps the registry, the balances and the scores. -/
theorem advanceSlot_quiet (ok : advanceSlot config checks state = .ok after)
    (inside : (state.slot + 1) % preset.SLOTS_PER_EPOCH ≠ 0) :
    after.validators = state.validators ∧ after.balances = state.balances ∧
      after.inactivityScores = state.inactivityScores := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have same : run.next = state.slot + 1 := by
    apply UInt64.toNat_inj.mp
    have bound := run.next.toNat_lt_size
    have sum := run.next_toNat
    rw [sum, UInt64.toNat_add, UInt64.toNat_one]
    simp only [UInt64.size] at bound
    omega
  have epochedOk := run.epochedOk
  rw [same, processEpochIfLastSlot_of_inside inside, Except.ok.injEq] at epochedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  rw [AdvanceSlotRun.result, ← epochedOk, cachedEq]
  exact ⟨rfl, rfl, rfl⟩

/-- Steps that credit nothing to a validator keep what the trace bound reads of it. -/
theorem quietSteps_kept
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {index : Nat} {key : Cryptography.Bls.BLSPubkey}
    -- Steps that credit nothing to the validator at `index` with `key` lead to `after`.
    (steps : Relation.ReflTransGen (QuietStep config checks index key) state after)
    -- Before the steps, the registry holds `validator` at `index`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- That validator has the given key.
    (keyed : validator.pubkey = key)
    -- It has a balance before the steps.
    (held : index < state.balances.data.size) :
    -- After the steps, the registry still holds a validator `now` at `index`.
    ∃ now, after.validators.data[index]? = some now ∧
      -- It keeps the key.
      now.pubkey = key ∧
      -- It keeps its effective balance.
      now.effectiveBalance = validator.effectiveBalance ∧
      -- It still has a balance.
      index < after.balances.data.size ∧
      -- That balance is no higher.
      BalanceNotRaised index state after ∧
      -- From Altair, it keeps its inactivity score.
      ScoreKept index state after := by
  induction steps with
  | refl => exact ⟨validator, found, keyed, rfl, held, .refl _ _, .refl _ _⟩
  | tail _ step kept => ?_
  obtain ⟨now, atNow, nowKey, nowBalance, nowHeld, raised, scored⟩ := kept
  cases step with
  | slot ok inside =>
    obtain ⟨validators, balances, scores⟩ := advanceSlot_quiet ok inside
    refine ⟨now, by rw [validators]; exact atNow, nowKey, nowBalance,
      by rw [balances]; exact nowHeld,
      raised.trans (.of_balances balances index), scored.trans (.of_scores scores index)⟩
  | block engine block ok notProposer unsigned undeposited =>
    -- A block keeps each score and each effective balance of the registry before it.
    --
    -- It raises no balance of a validator that it does not credit.
    obtain ⟨later, atLater, laterKey⟩ :=
      validators_getElem?_of_validatorKeys_prefix (frame_processBlock ok).pubkeysPrefix atNow
    have inside := (Array.getElem?_eq_some_iff.mp atNow).1
    have effective := effectiveKept_processBlock ok index inside
    simp only [effectiveAt, atNow, atLater, Option.map_some, Option.getD_some] at effective
    rw [← nowKey] at unsigned undeposited
    exact ⟨later, atLater, laterKey.trans nowKey,
      (UInt64.toNat_inj.mp effective).trans nowBalance,
      balance_lt_size_processBlock apart ok atNow nowHeld notProposer unsigned undeposited,
      raised.trans
        (balanceNotRaised_processBlock apart ok atNow nowHeld notProposer unsigned undeposited),
      scored.trans (scoreKept_processBlock ok inside)⟩

/-! ## Whether the validator compounds

A request to switch to compounding is the only step that changes whether a validator compounds.

It lowers the balance to at most the activation balance, and no later quiet step raises it.
-/

/-- From one state to another, the balance at a position does not rise.

The validator there keeps whether it compounds.

Otherwise it did not compound, and its balance ends at most the activation balance. -/
def CompoundingSwitch (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ validator, state.validators.data[index]? = some validator →
    ∃ later, after.validators.data[index]? = some later ∧
      actualBalanceAt ⟨fork, after⟩ index ≤ actualBalanceAt ⟨fork, state⟩ index ∧
      (hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator ∨
        hasCompoundingWithdrawalCredential validator = false ∧
          actualBalanceAt ⟨fork, after⟩ index ≤ preset.MIN_ACTIVATION_BALANCE.toNat)

theorem CompoundingSwitch.refl (index : Nat) (state : BeaconState preset fork) :
    CompoundingSwitch index state state :=
  fun validator found => ⟨validator, found, Nat.le_refl _, .inl rfl⟩

/-- A balance that does not rise keeps a switched validator within the activation balance. -/
theorem CompoundingSwitch.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : CompoundingSwitch index first second) (two : CompoundingSwitch index second third) :
    CompoundingSwitch index first third := by
  intro validator found
  obtain ⟨middle, atMiddle, down, kept⟩ := one validator found
  obtain ⟨later, atLater, down', kept'⟩ := two middle atMiddle
  refine ⟨later, atLater, Nat.le_trans down' down, ?_⟩
  rcases kept with same | ⟨plain, low⟩
  · rcases kept' with same' | ⟨plain', low'⟩
    · exact .inl (same'.trans same)
    · exact .inr ⟨by rw [← same]; exact plain', low'⟩
  · exact .inr ⟨plain, Nat.le_trans down' low⟩

/-- A step that keeps the registry, and does not raise the balance, keeps the validator. -/
private theorem CompoundingSwitch.of_validators {index : Nat}
    (same : after.validators = state.validators)
    (down : actualBalanceAt ⟨fork, after⟩ index ≤ actualBalanceAt ⟨fork, state⟩ index) :
    CompoundingSwitch index state after :=
  fun validator found => ⟨validator, by rw [same]; exact found, down, .inl rfl⟩

/-- Take a step that keeps whether each validator compounds, then one that may switch it.

If the balance does not rise over both, they switch it at most once.

The position must fit a validator index. -/
private theorem CompoundingSwitch.of_kept {index : Nat} (fits : index.toUInt64.toNat = index)
    {middle : BeaconState preset fork} (kept : BlockLedger.CompoundingKept state middle)
    (switch : CompoundingSwitch index middle after)
    (down : actualBalanceAt ⟨fork, after⟩ index ≤ actualBalanceAt ⟨fork, state⟩ index) :
    CompoundingSwitch index state after := by
  intro validator found
  obtain ⟨current, atCurrent, same⟩ := kept.position fits found
  obtain ⟨later, atLater, -, changed⟩ := switch current atCurrent
  refine ⟨later, atLater, down, ?_⟩
  rcases changed with same' | ⟨plain, low⟩
  · exact .inl (same'.trans same)
  · exact .inr ⟨by rw [← same]; exact plain, low⟩

/-- A ledger that moves no balance but conversions keeps the validator, or switches it.

A converted validator did not compound, and ends at most at the activation balance.

The position must fit a validator index. -/
private theorem CompoundingSwitch.of_ledger {index : Nat} (fits : index.toUInt64.toNat = index)
    {conv : Finset ValidatorIndex} (ledger : BlockLedger.Ledger state after ∅ conv 0 0 0) :
    CompoundingSwitch index state after := by
  intro validator found
  have up := ledger.up index.toUInt64
  simp only [fits, Pi.zero_apply, Nat.add_zero] at up
  by_cases converted : index.toUInt64 ∈ conv
  · have plain := ledger.fresh _ converted validator (by rw [fits]; exact found)
    obtain ⟨later, atLater, -⟩ := ledger.switched _ converted
    have low := ledger.converted _ converted
    simp only [fits, Pi.zero_apply, Nat.add_zero] at low atLater
    exact ⟨later, atLater, up, .inr ⟨plain, low⟩⟩
  · obtain ⟨later, atLater, same⟩ :=
      ledger.kept _ validator converted (by rw [fits]; exact found)
    rw [fits] at atLater
    exact ⟨later, atLater, up, .inl same⟩

/-- A balance that does not rise from a state with a balance reads no higher. -/
private theorem BalanceDown.actual {index : Nat} (down : BalanceDown index state after)
    {earlier : Gwei} (atState : state.balances.data[index]? = some earlier) :
    actualBalanceAt ⟨fork, after⟩ index ≤ actualBalanceAt ⟨fork, state⟩ index := by
  obtain ⟨later, atLater, low⟩ := down earlier atState
  simp only [actualBalanceAt, atState, atLater, Option.map_some, Option.getD_some]
  exact UInt64.le_iff_toNat_le.mp low

/-- From Electra a deposit of a block raises no balance, and keeps whether each validator compounds.

It only queues its amount, after a new validator at the end at most.

The balances need not match the validators, so the ledger of a deposit does not apply. -/
private theorem compoundingSwitch_processDeposit (electra : .pectra ≤ fork)
    {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) (index : Nat) :
    CompoundingSwitch index state after := by
  obtain ⟨-, -, next, -, applied⟩ := processDeposit_ok computed
  intro validator found
  rcases applyDeposit_cases applied with rfl | ⟨_, middle, pending, added, -, rfl⟩ | ⟨early, -⟩
  · exact ⟨validator, found, Nat.le_refl _, .inl rfl⟩
  · rcases added with rfl | ⟨-, added⟩
    · exact ⟨validator, found, Nat.le_refl _, .inl rfl⟩
    · have inside := (Array.getElem?_eq_some_iff.mp found).1
      obtain ⟨kept, balance, -, -⟩ :=
        addValidatorToRegistry_kept (Nat.le_trans (by decide) electra) added inside
      obtain ⟨later, atLater, same⟩ := kept index validator found
      refine ⟨later, atLater, ?_, .inl ?_⟩
      · show ((middle.balances.data[index]?).map (·.toNat)).getD 0 ≤
          ((state.balances.data[index]?).map (·.toNat)).getD 0
        rw [balance]
      · unfold hasCompoundingWithdrawalCredential
        rw [same.2.2.1]
  · exact absurd electra (Nat.not_le_of_lt early)

/-- From Electra, a block keeps whether a validator that it does not credit compounds. -/
theorem switch_processBlock
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) {index : Nat}
    -- The position fits a validator index.
    (fits : index.toUInt64.toNat = index) {validator : Validator}
    -- The registry holds `validator` at the position.
    (found : state.validators.data[index]? = some validator)
    -- The list of balances has an entry at the position.
    (held : index < state.balances.data.size)
    -- The proposer of the block sits at another position.
    (notProposer : block.proposerIndex.toNat ≠ index)
    -- From Altair, no member that signs the sync aggregate has the public key of `validator`.
    (unsigned : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
        member.2 = true → member.1 ≠ validator.pubkey)
    -- Before Heze, no deposit of the block carries the public key of `validator`.
    (undeposited : ∀ before : fork < .hegota, ∀ deposit ∈ (block.body.deposits before).data,
      deposit.data.pubkey ≠ validator.pubkey) :
    -- The balance never rises, and compounding stays or was off with the activation balance as cap.
    CompoundingSwitch index state after := by
  -- No part of the block raises the balance.
  obtain ⟨run, rfl, paid, operated, synced⟩ :=
    down_processBlock_parts apart computed found notProposer unsigned undeposited
  obtain ⟨balance, atStart⟩ : ∃ balance, state.balances.data[index]? = some balance :=
    ⟨_, Array.getElem?_eq_getElem held⟩
  obtain ⟨paidBalance, atPaid, -⟩ := paid balance atStart
  obtain ⟨operatedBalance, atOperated, -⟩ := operated paidBalance atPaid
  -- From Gloas the payload of the parent runs the requests, and may switch the validator.
  have parentStep : CompoundingSwitch index state run.input.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨_, ledger, -⟩ :=
        BlockLedger.ledger_processParentExecutionPayload (run.input.parentedOk gloas)
      exact .of_ledger fits ledger
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _ _
  -- The header, the payload or the bid, the reveal and the vote keep the credentials.
  have inputKept : BlockLedger.CompoundingKept run.input.parented run.input.result := by
    have executed : BlockLedger.CompoundingKept run.input.headed run.input.executed := by
      by_cases bellatrix : .bellatrix ≤ fork
      · obtain ⟨_, ledger, -⟩ :=
          BlockLedger.ledger_processBlockExecution (run.input.executedOk bellatrix)
        exact .of_ledger ledger
      · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
        exact .refl _
    have voted : BlockLedger.CompoundingKept run.input.revealed run.input.result := by
      by_cases early : fork < .hegota
      · exact .of_ledger (BlockLedger.ledger_processEth1Data (run.input.votedOk early))
      · rw [StateBeforeOperationsRun.result, run.input.votedSkipped (Nat.le_of_not_lt early)]
        exact .refl _
    exact (BlockLedger.CompoundingKept.of_ledger
      (BlockLedger.ledger_processBlockHeader run.input.headedOk)).trans <| executed.trans <|
      (BlockLedger.CompoundingKept.of_ledger
        (BlockLedger.ledger_processRandao run.input.revealedOk)).trans voted
  -- The slashings and attestations keep the credentials.
  --
  -- Before Gloas the requests end the operations, and may switch the validator.
  obtain ⟨attested, first, last⟩ :=
    processOperations_parts_of BlockLedger.CompoundingKept (CompoundingSwitch index)
      BlockLedger.CompoundingKept.refl (fun one two => one.trans two)
      (fun ok => by
        obtain ⟨_, _, _, -, -, -, -, ledger, -⟩ := BlockLedger.ledger_processProposerSlashing ok
        exact .of_ledger ledger)
      (fun ok => by
        obtain ⟨_, _, -, -, -, ledger⟩ := BlockLedger.ledger_processAttesterSlashing ok
        exact .of_ledger ledger)
      (fun ok => .of_validators (processAttestation_registry ok).1)
      (CompoundingSwitch.refl index) (fun one two => one.trans two)
      (fun ok => compoundingSwitch_processDeposit electra ok index)
      (fun ok => .of_ledger fits (BlockLedger.ledger_processVoluntaryExit ok))
      (fun ok => .of_ledger fits (BlockLedger.ledger_processBlsToExecutionChange ok))
      (fun ok => by
        obtain ⟨_, ledger, -⟩ := BlockLedger.ledger_processExecutionRequests ok
        exact .of_ledger fits ledger)
      run.operatedOk
  -- The sync aggregate keeps the registry.
  have syncKept : run.result.validators = run.operated.validators := by
    by_cases altair : .altair ≤ fork ∧ fork < .pq
    · exact (BlockLedger.processSyncAggregate_kept (run.syncedOk altair)).1
    · rw [BlockRun.result, run.syncedBefore altair]
  exact parentStep.trans <|
    (CompoundingSwitch.of_kept fits (inputKept.trans first) last (operated.actual atPaid)).trans
      (.of_validators syncKept (synced.actual atOperated))

/-- From Electra, steps that credit nothing to a validator keep whether it compounds. -/
theorem quietSteps_switch
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The position fits a validator index.
    {index : Nat} (fits : index.toUInt64.toNat = index)
    {key : Cryptography.Bls.BLSPubkey}
    -- Steps that credit nothing to the position or to `key` lead from `state` to `after`.
    (steps : Relation.ReflTransGen (QuietStep config checks index key) state after)
    -- The registry holds `validator` at the position.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The public key of `validator` is `key`.
    (keyed : validator.pubkey = key)
    -- The list of balances has an entry at the position.
    (held : index < state.balances.data.size) :
    -- The balance never rises, and compounding stays or was off with the activation balance as cap.
    CompoundingSwitch index state after := by
  induction steps with
  | refl => exact .refl _ _
  | @tail middle last prior step switched => ?_
  obtain ⟨now, atNow, nowKey, -, nowHeld, -, -⟩ := quietSteps_kept apart prior found keyed held
  refine switched.trans ?_
  cases step with
  | slot ok inside =>
    obtain ⟨validators, balances, -⟩ := advanceSlot_quiet ok inside
    exact .of_validators validators (by simp only [actualBalanceAt, balances, Nat.le_refl])
  | block engine block ok notProposer unsigned undeposited =>
    rw [← nowKey] at unsigned undeposited
    exact switch_processBlock apart electra ok fits atNow nowHeld notProposer unsigned undeposited

end EthLib.Consensus
