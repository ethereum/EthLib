module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.BlockStep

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
  - From Altair, no member that signs its sync aggregate has the key.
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
      -- From Altair no member that signs its sync aggregate has the key.
      (unsigned : ∀ altair : .altair ≤ fork,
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
  rw [same, epochIfLast_of_inside inside, Except.ok.injEq] at epochedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  rw [AdvanceSlotRun.result, ← epochedOk, cachedEq]
  exact ⟨rfl, rfl, rfl⟩

/-- Steps that credit nothing to a validator keep what the trace bound reads of it.

The validator has a balance and the given key before the steps.

After them it keeps its position, its key, its effective balance and its score.

It still has a balance, and that balance is no higher.

The mixes must span more than the seed lookahead plus two epochs. -/
theorem quietSteps_kept
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {index : Nat} {key : Cryptography.Bls.BLSPubkey}
    (steps : Relation.ReflTransGen (QuietStep config checks index key) state after)
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    (keyed : validator.pubkey = key) (held : index < state.balances.data.size) :
    ∃ now, after.validators.data[index]? = some now ∧ now.pubkey = key ∧
      now.effectiveBalance = validator.effectiveBalance ∧
      index < after.balances.data.size ∧ BalanceNotRaised index state after ∧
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

/-! ## Whether the validator compounds -/

/-- From one state to another, the validator at a position keeps whether it compounds. -/
private def CompoundingKept (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ validator, state.validators.data[index]? = some validator →
    ∃ later, after.validators.data[index]? = some later ∧
      hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator

private theorem CompoundingKept.refl (index : Nat) (state : BeaconState preset fork) :
    CompoundingKept index state state :=
  fun validator found => ⟨validator, found, rfl⟩

private theorem CompoundingKept.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : CompoundingKept index first second) (two : CompoundingKept index second third) :
    CompoundingKept index first third := by
  intro validator found
  obtain ⟨middle, atMiddle, same⟩ := one validator found
  obtain ⟨later, atLater, same'⟩ := two middle atMiddle
  exact ⟨later, atLater, same'.trans same⟩

/-- A step that keeps the registry keeps whether the validator compounds. -/
private theorem CompoundingKept.of_validators {index : Nat}
    (same : after.validators = state.validators) : CompoundingKept index state after :=
  fun validator found => ⟨validator, by rw [same]; exact found, rfl⟩

/-- A ledger that converts no validator keeps whether the validator compounds.

The position must fit a validator index. -/
private theorem CompoundingKept.of_ledger {index : Nat} (fits : index.toUInt64.toNat = index)
    {paid : Finset ValidatorIndex} {sync other slash : ValidatorIndex → Nat}
    (ledger : BlockLedger.Ledger state after paid ∅ sync other slash) :
    CompoundingKept index state after := by
  intro validator found
  obtain ⟨later, atLater, same⟩ :=
    ledger.kept index.toUInt64 validator (Finset.notMem_empty _) (by rw [fits]; exact found)
  rw [fits] at atLater
  exact ⟨later, atLater, same⟩

/-- From one state to another, the balance at a position does not rise.

The validator there keeps whether it compounds.

Otherwise it did not compound, and its balance ends at most the activation balance. -/
private def SwitchStep (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ validator, state.validators.data[index]? = some validator →
    ∃ later, after.validators.data[index]? = some later ∧
      actualBalanceAt ⟨fork, after⟩ index ≤ actualBalanceAt ⟨fork, state⟩ index ∧
      (hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator ∨
        hasCompoundingWithdrawalCredential validator = false ∧
          actualBalanceAt ⟨fork, after⟩ index ≤ preset.MIN_ACTIVATION_BALANCE.toNat)

private theorem SwitchStep.refl (index : Nat) (state : BeaconState preset fork) :
    SwitchStep index state state :=
  fun validator found => ⟨validator, found, Nat.le_refl _, .inl rfl⟩

/-- A balance that does not rise keeps a switched validator within the activation balance. -/
private theorem SwitchStep.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : SwitchStep index first second) (two : SwitchStep index second third) :
    SwitchStep index first third := by
  intro validator found
  obtain ⟨middle, atMiddle, down, kept⟩ := one validator found
  obtain ⟨later, atLater, down', kept'⟩ := two middle atMiddle
  refine ⟨later, atLater, Nat.le_trans down' down, ?_⟩
  rcases kept with same | ⟨plain, low⟩
  · rcases kept' with same' | ⟨plain', low'⟩
    · exact .inl (same'.trans same)
    · exact .inr ⟨by rw [← same]; exact plain', low'⟩
  · exact .inr ⟨plain, Nat.le_trans down' low⟩

/-- A step that keeps the balances and whether the validator compounds is a switch step. -/
private theorem SwitchStep.of_kept {index : Nat} (kept : CompoundingKept index state after)
    (balances : after.balances = state.balances) : SwitchStep index state after := by
  intro validator found
  obtain ⟨later, atLater, same⟩ := kept validator found
  exact ⟨later, atLater, by simp only [actualBalanceAt, balances, Nat.le_refl], .inl same⟩

/-- A ledger that moves no balance but conversions is a switch step.

A converted validator did not compound, and ends at most at the activation balance.

The position must fit a validator index. -/
private theorem SwitchStep.of_ledger {index : Nat} (fits : index.toUInt64.toNat = index)
    {conv : Finset ValidatorIndex} (ledger : BlockLedger.Ledger state after ∅ conv 0 0 0) :
    SwitchStep index state after := by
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

/-- From Electra a deposit of a block raises no balance, and keeps each validator.

It only queues its amount. -/
private theorem switchStep_processDeposit (electra : .pectra ≤ fork) {before : fork < .hegota}
    {deposit : Deposit} (computed : processDeposit config checks before state deposit = .ok after)
    (index : Nat) : SwitchStep index state after := by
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

/-- A change of BLS credentials keeps the balances, and both prefixes do not compound. -/
private theorem switchStep_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after)
    (index : Nat) : SwitchStep index state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  obtain ⟨inside, written⟩ := setValidator_ok run.nextOk
  have read := getValidator_eq_ok_iff.mp run.validatorOk
  show SwitchStep index state run.next
  rw [written]
  refine SwitchStep.of_kept (fun validator found => ?_) rfl
  by_cases same : index = signed.message.validatorIndex.toNat
  · subst same
    rw [read, Option.some.injEq] at found
    subst found
    refine ⟨{ run.validator with
      withdrawalCredentials := executionCredentials signed.message.toExecutionAddress },
      by simp [BeaconState.putValidator], ?_⟩
    -- Credentials of either prefix do not compound.
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, run.blsPrefix,
      executionCredentials_prefix, BLS_WITHDRAWAL_PREFIX, ETH1_ADDRESS_WITHDRAWAL_PREFIX,
      COMPOUNDING_WITHDRAWAL_PREFIX]
  · exact ⟨validator, by simpa [BeaconState.putValidator, Ne.symm same] using found, rfl⟩

/-- From Electra, a block keeps whether a validator that it does not credit compounds.

Otherwise the validator did not compound, and its balance ends at most the activation balance. -/
theorem switch_processBlock
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (electra : .pectra ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) {index : Nat}
    (fits : index.toUInt64.toNat = index) {validator : Validator}
    (found : state.validators.data[index]? = some validator)
    (held : index < state.balances.data.size)
    (notProposer : block.proposerIndex.toNat ≠ index)
    (unsigned : ∀ altair : .altair ≤ fork,
      ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
        member.2 = true → member.1 ≠ validator.pubkey)
    (undeposited : ∀ before : fork < .hegota, ∀ deposit ∈ (block.body.deposits before).data,
      deposit.data.pubkey ≠ validator.pubkey) :
    ∃ later, after.validators.data[index]? = some later ∧
      (hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator ∨
        hasCompoundingWithdrawalCredential validator = false ∧
          actualBalanceAt ⟨fork, after⟩ index ≤ preset.MIN_ACTIVATION_BALANCE.toNat) := by
  -- A request to switch to compounding is the only step that changes it.
  --
  -- That request lowers the balance to at most the activation balance.
  --
  -- No later step of the block raises it.
  obtain ⟨run, rfl, paid, operated, synced⟩ :=
    down_processBlock_parts apart computed found notProposer unsigned undeposited
  -- The balance has a value after the payload of the parent and after the operations.
  obtain ⟨balance, atStart⟩ : ∃ balance, state.balances.data[index]? = some balance :=
    ⟨_, Array.getElem?_eq_getElem held⟩
  obtain ⟨paidBalance, atPaid, -⟩ := paid balance atStart
  obtain ⟨operatedBalance, atOperated, -⟩ := operated paidBalance atPaid
  -- From either one the balance does not rise to the end of the block.
  have tail {u : BeaconState preset fork} {earlier : Gwei} (down : BalanceDown index u run.result)
      (atU : u.balances.data[index]? = some earlier) :
      actualBalanceAt ⟨fork, run.result⟩ index ≤ actualBalanceAt ⟨fork, u⟩ index := by
    obtain ⟨later, atLater, low⟩ := down earlier atU
    simp only [actualBalanceAt, atU, atLater, Option.map_some, Option.getD_some]
    exact UInt64.le_iff_toNat_le.mp low
  have fromParent : BalanceDown index run.input.parented run.result := by
    intro earlier atEarlier
    obtain ⟨middle, atMiddle, low⟩ := operated earlier atEarlier
    obtain ⟨later, atLater, low'⟩ := synced middle atMiddle
    exact ⟨later, atLater, UInt64.le_trans low' low⟩
  -- From Gloas the payload of the parent runs the requests, and may switch the validator.
  have parentStep : SwitchStep index state run.input.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨_, ledger, -⟩ :=
        BlockLedger.ledger_processParentExecutionPayload (run.input.parentedOk gloas)
      exact SwitchStep.of_ledger fits ledger
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact SwitchStep.refl _ _
  -- The header, the payload or the bid, the reveal and the vote keep the credentials.
  have inputKept : CompoundingKept index run.input.parented run.input.result := by
    have executed : CompoundingKept index run.input.headed run.input.executed := by
      by_cases bellatrix : .bellatrix ≤ fork
      · obtain ⟨_, ledger, -⟩ :=
          BlockLedger.ledger_processBlockExecution (run.input.executedOk bellatrix)
        exact CompoundingKept.of_ledger fits ledger
      · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
        exact CompoundingKept.refl _ _
    have voted : CompoundingKept index run.input.revealed run.input.result := by
      by_cases early : fork < .hegota
      · exact CompoundingKept.of_ledger fits
          (BlockLedger.ledger_processEth1Data (run.input.votedOk early))
      · rw [StateBeforeOperationsRun.result, run.input.votedSkipped (Nat.le_of_not_lt early)]
        exact CompoundingKept.refl _ _
    exact (CompoundingKept.of_ledger fits
      (BlockLedger.ledger_processBlockHeader run.input.headedOk)).trans <| executed.trans <|
      (CompoundingKept.of_ledger fits
        (BlockLedger.ledger_processRandao run.input.revealedOk)).trans voted
  -- Before Gloas the requests end the operations, and may switch the validator.
  obtain ⟨attested, first, last⟩ :=
    processOperations_parts_of (CompoundingKept index) (SwitchStep index)
      (CompoundingKept.refl index) (fun one two => one.trans two)
      (fun ok => by
        obtain ⟨_, _, _, -, -, -, -, ledger, -⟩ := BlockLedger.ledger_processProposerSlashing ok
        exact CompoundingKept.of_ledger fits ledger)
      (fun ok => by
        obtain ⟨_, _, -, -, -, ledger⟩ := BlockLedger.ledger_processAttesterSlashing ok
        exact CompoundingKept.of_ledger fits ledger)
      (fun ok => CompoundingKept.of_validators (processAttestation_registry ok).1)
      (SwitchStep.refl index) (fun one two => one.trans two)
      (fun ok => switchStep_processDeposit electra ok index)
      (fun ok => SwitchStep.of_ledger fits (BlockLedger.ledger_processVoluntaryExit ok))
      (fun ok => switchStep_processBlsToExecutionChange ok index)
      (fun ok => by
        obtain ⟨_, ledger, -⟩ := BlockLedger.ledger_processExecutionRequests ok
        exact SwitchStep.of_ledger fits ledger)
      run.operatedOk
  -- The sync aggregate keeps the registry.
  have syncKept : run.result.validators = run.operated.validators := by
    by_cases altair : .altair ≤ fork
    · exact (BlockLedger.processSyncAggregate_kept (run.syncedOk altair)).1
    · rw [run.result_of_lt_altair (Nat.lt_of_not_le altair)]
  obtain ⟨parented, atParented, -, parentCase⟩ := parentStep validator found
  obtain ⟨input, atInput, inputSame⟩ := inputKept parented atParented
  obtain ⟨prefixed, atPrefixed, prefixSame⟩ := first input atInput
  obtain ⟨later, atLater, -, operationsCase⟩ := last prefixed atPrefixed
  refine ⟨later, by rw [syncKept]; exact atLater, ?_⟩
  rcases parentCase with same | ⟨plain, low⟩
  · have kept := prefixSame.trans (inputSame.trans same)
    rcases operationsCase with same' | ⟨plain', low'⟩
    · exact .inl (same'.trans kept)
    · exact .inr ⟨by rw [← kept]; exact plain', Nat.le_trans (tail synced atOperated) low'⟩
  · exact .inr ⟨plain, Nat.le_trans (tail fromParent atPaid) low⟩

/-- From Electra, steps that credit nothing to a validator keep whether it compounds.

Otherwise it did not compound, and its balance ends at most the activation balance.

The position must fit a validator index. -/
theorem quietSteps_switch
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (electra : .pectra ≤ fork) {index : Nat} (fits : index.toUInt64.toNat = index)
    {key : Cryptography.Bls.BLSPubkey}
    (steps : Relation.ReflTransGen (QuietStep config checks index key) state after)
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    (keyed : validator.pubkey = key) (held : index < state.balances.data.size) :
    ∃ later, after.validators.data[index]? = some later ∧
      (hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator ∨
        hasCompoundingWithdrawalCredential validator = false ∧
          actualBalanceAt ⟨fork, after⟩ index ≤ preset.MIN_ACTIVATION_BALANCE.toNat) := by
  induction steps with
  | refl => exact ⟨validator, found, .inl rfl⟩
  | @tail middle last prior step kept => ?_
  obtain ⟨now, atNow, nowKey, -, nowHeld, -, -⟩ := quietSteps_kept apart prior found keyed held
  obtain ⟨current, atCurrent, relation⟩ := kept
  rw [atNow, Option.some.injEq] at atCurrent
  subst atCurrent
  cases step with
  | slot ok inside =>
    obtain ⟨validators, balances, -⟩ := advanceSlot_quiet ok inside
    refine ⟨now, by rw [validators]; exact atNow, ?_⟩
    simpa only [actualBalanceAt, balances] using relation
  | block engine block ok notProposer unsigned undeposited =>
    rw [← nowKey] at unsigned undeposited
    obtain ⟨later, atLater, switched⟩ :=
      switch_processBlock apart electra ok fits atNow nowHeld notProposer unsigned undeposited
    -- The block raises no balance of the validator.
    have size := balance_lt_size_processBlock apart ok atNow nowHeld notProposer unsigned
      undeposited
    obtain ⟨earlier, atEarlier, low⟩ :=
      balanceNotRaised_processBlock apart ok atNow nowHeld notProposer unsigned undeposited _
        (Array.getElem?_eq_getElem size)
    have lower : actualBalanceAt ⟨fork, last⟩ index ≤ actualBalanceAt ⟨fork, middle⟩ index := by
      simp only [actualBalanceAt, Array.getElem?_eq_getElem size, atEarlier, Option.map_some,
        Option.getD_some]
      exact UInt64.le_iff_toNat_le.mp low
    refine ⟨later, atLater, ?_⟩
    rcases relation with same | ⟨plain, low'⟩
    · rcases switched with same' | ⟨plain', low''⟩
      · exact .inl (same'.trans same)
      · exact .inr ⟨by rw [← same]; exact plain', low''⟩
    · exact .inr ⟨plain, Nat.le_trans lower low'⟩

end EthLib.Consensus
