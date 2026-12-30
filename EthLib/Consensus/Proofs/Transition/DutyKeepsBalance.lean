module

public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.RewardDeltas
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.WithdrawalCredentials

/-!
# Proofs: a validator that does its duty loses balance only to its withdrawals

From Electra to Heze, a validator that does its duty loses balance only to its withdrawals.

The chain records its timely source and target votes, and the signatures of its sync seats.

It also stays unslashed, does not switch to compounding, and is the source of no consolidation.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.BlockLedger

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The operations of a block -/

/-- A step keeps one balance for each validator, and a validator's slashing mark and credentials.

If the validator ends unslashed and did not switch to compounding, its balance does not fall. -/
private def BalanceHeld (i : ValidatorIndex) (s t : BeaconState preset fork) : Prop :=
  BalancesMatch s → BalancesMatch t ∧ ∀ v, s.validators.data[i.toNat]? = some v →
    ∃ w, t.validators.data[i.toNat]? = some w ∧
    (v.slashed = true → w.slashed = true) ∧
    (hasCompoundingWithdrawalCredential v = true → hasCompoundingWithdrawalCredential w = true) ∧
    (w.slashed = false →
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) →
      actualBalanceAt ⟨fork, s⟩ i.toNat ≤ actualBalanceAt ⟨fork, t⟩ i.toNat)

private theorem BalanceHeld.refl (i : ValidatorIndex) (s : BeaconState preset fork) :
    BalanceHeld i s s :=
  fun m => ⟨m, fun v found => ⟨v, found, id, id, fun _ _ => Nat.le_refl _⟩⟩

private theorem BalanceHeld.trans {i : ValidatorIndex} {s u t : BeaconState preset fork}
    (one : BalanceHeld i s u) (two : BalanceHeld i u t) : BalanceHeld i s t := by
  intro matched
  obtain ⟨matchedM, one⟩ := one matched
  obtain ⟨matchedT, two⟩ := two matchedM
  refine ⟨matchedT, fun v found => ?_⟩
  obtain ⟨m, atM, slashedM, compM, balM⟩ := one v found
  obtain ⟨w, atW, slashedW, compW, balW⟩ := two m atM
  refine ⟨w, atW, slashedW ∘ slashedM, compW ∘ compM, fun clean same => ?_⟩
  refine Nat.le_trans (balM ?_ fun c => same (compW c)) (balW clean fun c => compM (same c))
  cases flag : m.slashed with
  | false => rfl
  | true => rw [slashedW flag] at clean; cases clean

/-- A ledger with no withdrawal and no sync amount, charging only slashed validators, holds each. -/
private theorem BalanceHeld.of_ledger {i : ValidatorIndex} {s t : BeaconState preset fork}
    (frame : Frame s t)
    {conv : Finset ValidatorIndex} {other slash : ValidatorIndex → ℕ}
    (ledger : Ledger s t ∅ conv 0 other slash)
    (marks : slash i ≠ 0 → ∃ w, t.validators.data[i.toNat]? = some w ∧ w.slashed = true) :
    BalanceHeld i s t := by
  refine fun matched => ⟨frame.balancesMatch matched, fun v found => ?_⟩
  have inside : i.toNat < t.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 frame.registryGrows
  have atW := Array.getElem?_eq_getElem inside
  refine ⟨_, atW, frame.slashed _ _ _ found atW, fun comp => ?_, fun clean same => ?_⟩
  · by_cases switched : i ∈ conv
    · rw [ledger.fresh i switched v found] at comp
      cases comp
    · obtain ⟨w, atW', kept⟩ := ledger.kept i v switched found
      obtain rfl := Option.some.inj (atW.symm.trans atW')
      rw [kept]
      exact comp
  · have quiet : i ∉ conv := by
      intro switched
      obtain ⟨w, atW', comp⟩ := ledger.switched i switched
      obtain rfl := Option.some.inj (atW.symm.trans atW')
      have := same comp
      rw [ledger.fresh i switched v found] at this
      cases this
    have free : slash i = 0 := by
      by_contra charged
      obtain ⟨w, atW', marked⟩ := marks charged
      obtain rfl := Option.some.inj (atW.symm.trans atW')
      rw [marked] at clean
      cases clean
    have down := ledger.down i (Finset.notMem_empty i) quiet
    rw [free] at down
    simpa using down

private theorem held_processProposerSlashing {i : ValidatorIndex} {s t : BeaconState preset fork}
    {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks s slashing = .ok t) : BalanceHeld i s t := by
  obtain ⟨proposer, slashed, validator, -, -, -, marked, ledger, -⟩ :=
    ledger_processProposerSlashing computed
  refine .of_ledger (frame_processProposerSlashing computed).toFrame ledger fun charged => ?_
  by_cases same : i = slashed
  · rw [same]
    exact marked
  · simp [same] at charged

private theorem held_processAttesterSlashing {i : ValidatorIndex} {s t : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks s slashing = .ok t) : BalanceHeld i s t := by
  obtain ⟨proposer, slashed, -, marks, -, ledger⟩ := ledger_processAttesterSlashing computed
  refine .of_ledger (frame_processAttesterSlashing computed).toFrame ledger fun charged => ?_
  by_cases member : i ∈ slashed
  · obtain ⟨_, later, -, -, atLater, marked⟩ := marks i member
    exact ⟨later, atLater, marked⟩
  · simp [member] at charged

/-- A step that keeps the registry and raises the balance at the index holds it. -/
private theorem BalanceHeld.of_rises {i : ValidatorIndex} {s t : BeaconState preset fork}
    (frame : Frame s t) (validators : t.validators = s.validators)
    (rises : ∀ v, s.validators.data[i.toNat]? = some v → BalanceRises i.toNat s t) :
    BalanceHeld i s t :=
  fun matched => ⟨frame.balancesMatch matched, fun v found =>
    ⟨v, by rw [validators]; exact found, id, id, fun _ _ =>
      BalanceNotLowered.actualBalanceAt_le (rises v found)⟩⟩

private theorem held_processAttestation {i : ValidatorIndex} {s t : BeaconState preset fork}
    {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    BalanceHeld i s t :=
  .of_rises (frame_processAttestation computed) (processAttestation_registry computed).1
    fun _ _ => balanceRises_processAttestation computed i.toNat

/-- The operations of a block hold each validator.

A deposit, an exit or a credential change lowers no balance.

A request lowers only the balance of a validator that switches to compounding. -/
private theorem held_processOperations {i : ValidatorIndex} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks s body parentSlot = .ok t) : BalanceHeld i s t := by
  obtain ⟨m, one, two⟩ := processOperations_parts_of (BalanceHeld i) (BalanceHeld i)
    (BalanceHeld.refl i) BalanceHeld.trans
    held_processProposerSlashing held_processAttesterSlashing held_processAttestation
    (BalanceHeld.refl i) BalanceHeld.trans
    (fun ok => by
      intro matched
      obtain ⟨_, _, ledger, -⟩ := ledger_processDeposit matched ok
      exact BalanceHeld.of_ledger (frame_processDeposit ok).toFrame ledger (by simp) matched)
    (fun ok => BalanceHeld.of_ledger (frame_processVoluntaryExit ok).toFrame
      (ledger_processVoluntaryExit ok) (by simp))
    (fun ok => BalanceHeld.of_ledger (frame_processBlsToExecutionChange ok).toFrame
      (ledger_processBlsToExecutionChange ok) (by simp))
    (fun ok => by
      obtain ⟨conv, ledger, -⟩ := ledger_processExecutionRequests ok
      exact BalanceHeld.of_ledger (frame_processExecutionRequests ok).toFrame ledger (by simp))
    computed
  exact one.trans two

/-- From Gloas, the payload of the parent, with its requests, holds each validator. -/
private theorem held_processParentExecutionPayload {i : ValidatorIndex}
    {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    BalanceHeld i s t := by
  obtain ⟨conv, ledger, -⟩ := ledger_processParentExecutionPayload computed
  exact .of_ledger (frame_processParentExecutionPayload computed).toFrame ledger (by simp)

/-- From Altair to Heze, a sync aggregate holds a validator whose seats all have their bit set. -/
private theorem held_syncAggregate {i : ValidatorIndex} {s t : BeaconState preset fork}
    -- The fork is from Altair to Heze.
    {altair : .altair ≤ fork ∧ fork < .pq} {aggregate : SyncAggregate preset}
    -- The sync aggregate takes `s` to `t`.
    (computed : processSyncAggregate config checks s altair aggregate = .ok t)
    -- Each seat with the key of the validator at the index has its bit set.
    (signed : ∀ v, s.validators.data[i.toNat]? = some v →
      ∀ member ∈ ((s.currentSyncCommittee altair).value.pubkeys.toArray.zip
        aggregate.syncCommitteeBits.bits.toArray).toList,
        member.1 = v.pubkey → member.2 = true) : BalanceHeld i s t :=
  .of_rises (frame_processSyncAggregate computed).toFrame (processSyncAggregate_kept computed).1
    fun v found => balanceRises_processSyncAggregate_of_signed computed found (signed v found)

/-! ## A stretch of the chain -/

/-- The sum of the withdrawals of a list that name a validator. -/
private abbrev withdrawnFor (i : ValidatorIndex) (paid : List Withdrawal) : Nat :=
  ((paid.filter (·.validatorIndex = i)).map (·.amount.toNat)).sum

/-- A stretch keeps a validator's key, slashing mark and compounding credentials.

If the validator ends unslashed and did not switch to compounding, it loses at most a withdrawal.

It loses only the listed withdrawals that name it. -/
private def BalanceOwed (i : ValidatorIndex) (x y : ForkedBeaconState preset)
    (paid : List Withdrawal) : Prop :=
  BalancesMatch x.state → BalancesMatch y.state ∧
    ∀ v, x.state.validators.data[i.toNat]? = some v →
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧ w.pubkey = v.pubkey ∧
        (v.slashed = true → w.slashed = true) ∧
        (hasCompoundingWithdrawalCredential v = true →
          hasCompoundingWithdrawalCredential w = true) ∧
        (w.slashed = false →
          (hasCompoundingWithdrawalCredential w = true →
            hasCompoundingWithdrawalCredential v = true) →
          actualBalanceAt x i.toNat ≤ actualBalanceAt y i.toNat + withdrawnFor i paid)

private theorem BalanceOwed.refl (i : ValidatorIndex) (x : ForkedBeaconState preset) :
    BalanceOwed i x x [] :=
  fun matched => ⟨matched, fun v found => ⟨v, found, rfl, id, id, fun _ _ => by simp⟩⟩

private theorem BalanceOwed.trans {i : ValidatorIndex} {x y z : ForkedBeaconState preset}
    {p q : List Withdrawal} (one : BalanceOwed i x y p) (two : BalanceOwed i y z q) :
    BalanceOwed i x z (p ++ q) := by
  intro matched
  obtain ⟨matchedM, first⟩ := one matched
  obtain ⟨matchedT, second⟩ := two matchedM
  refine ⟨matchedT, fun v found => ?_⟩
  obtain ⟨m, atM, keyM, slashedM, compM, balM⟩ := first v found
  obtain ⟨w, atW, keyW, slashedW, compW, balW⟩ := second m atM
  refine ⟨w, atW, keyW.trans keyM, slashedW ∘ slashedM, compW ∘ compM, fun clean same => ?_⟩
  have early := balM (by
    cases flag : m.slashed with
    | false => rfl
    | true => rw [slashedW flag] at clean; cases clean) fun c => same (compW c)
  have late := balW clean fun c => compM (same c)
  simp only [withdrawnFor, List.filter_append, List.map_append, List.sum_append] at early late ⊢
  omega

/-- A stretch that keeps the registry and the balances owes nothing. -/
private theorem BalanceOwed.of_data {i : ValidatorIndex} {x y : ForkedBeaconState preset}
    (validators : y.state.validators.data = x.state.validators.data)
    (balances : y.state.balances.data = x.state.balances.data) : BalanceOwed i x y [] :=
  fun matched => ⟨by unfold BalancesMatch at matched ⊢; rw [validators, balances]; exact matched,
    fun v found => ⟨v, by rw [validators]; exact found, rfl, id, id, fun _ _ => by
      simp [actualBalanceAt, balances]⟩⟩

/-- A step that holds a validator and keeps the keys owes it nothing. -/
private theorem BalanceOwed.of_held {i : ValidatorIndex} {s t : BeaconState preset fork}
    (keys : validatorKeys s <+: validatorKeys t) (held : BalanceHeld i s t) :
    BalanceOwed i ⟨fork, s⟩ ⟨fork, t⟩ [] := by
  intro matched
  obtain ⟨matchedT, each⟩ := held matched
  refine ⟨matchedT, fun v found => ?_⟩
  obtain ⟨w, atW, slashed, comp, balance⟩ := each v found
  obtain ⟨u, atU, key⟩ := validators_getElem?_of_validatorKeys_prefix keys found
  cases Option.some.inj (atU.symm.trans atW)
  exact ⟨_, atW, key, slashed, comp, fun clean same => Nat.le_add_right_of_le (balance clean same)⟩

/-! ## One slot, with its epoch and its upgrades -/

/-- An epoch owes nothing to a validator that voted in time and no consolidation drains. -/
private theorem owed_epoch {i : ValidatorIndex} {s t : BeaconState preset fork}
    -- From Altair, the epoch transition takes `s` to `t`.
    (altair : .altair ≤ fork) (computed : processEpoch config checks s = .ok t)
    -- The registry is within its limit.
    (within : s.RegistryWithinLimit)
    -- If the validator is eligible, it has the timely source and target flags of the last epoch.
    (voted : ∀ v, s.validators.data[i.toNat]? = some v →
      isEligibleValidator (getPreviousEpoch s) v = .ok true →
      ∃ flags, (s.previousEpochParticipation altair).data[i.toNat]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- From Electra, no pending consolidation has it as its source.
    (unsourced : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (s.pendingConsolidations electra).data,
        consolidation.sourceIndex ≠ i) :
    -- The epoch owes it nothing.
    BalanceOwed i ⟨fork, s⟩ ⟨fork, t⟩ [] := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  have kept : justified.validators = s.validators ∧ justified.balances = s.balances := by
    have edge : EpochStage.Edge config checks .justification s justified := justifiedOk
    have := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    exact ⟨this.1, this.2.1⟩
  refine .of_held ?_ (fun matched => ⟨?_, fun v found => ?_⟩)
  · have := frame.pubkeysPrefix
    simpa only [validatorKeys, kept.1] using this
  · refine frame.balancesMatch ?_
    unfold BalancesMatch at matched ⊢
    rw [kept.1, kept.2]
    exact matched
  · obtain ⟨w, atW, credentials⟩ := processEpochAltair_credentials (altair := altair)
      (by rwa [← processEpoch_of_altair altair]) found
    have marks : v.slashed = true → w.slashed = true :=
      frame.slashed _ v w (by rw [kept.1]; exact found) atW
    refine ⟨w, atW, marks, fun comp => ?_, fun clean _ => ?_⟩
    · unfold hasCompoundingWithdrawalCredential at comp ⊢
      rwa [credentials]
    · have unslashed : v.slashed = false := by
        cases flag : v.slashed with
        | false => rfl
        | true => rw [marks flag] at clean; cases clean
      exact (processEpoch_balanceNotLowered_of_voted altair computed within found unslashed
        (voted v found) fun electra c member named =>
          unsourced electra c member (UInt64.toNat_inj.mp named)).actualBalanceAt_le

/-- From Electra and before PQ, the upgrades of a slot keep the registry and the balances. -/
private theorem owed_upgrades {i : ValidatorIndex} {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (electra : .pectra ≤ s.fork)
    (early : t.fork < .pq) : BalanceOwed i s t [] := by
  obtain ⟨-, validators, balances⟩ := processUpgrades_induction_within
    (property := fun z => .pectra ≤ z.fork ∧ z.state.validators.data = s.state.validators.data ∧
      z.state.balances.data = s.state.balances.data)
    (fun {a b} ⟨electraA, validators, balances⟩ upgradeOk within =>
      ⟨Nat.le_trans electraA (Nat.le_of_lt b.2),
        (upgradeNext_validators_of_electra electraA upgradeOk within).trans validators,
        (upgradeNext_balances_of_electra electraA upgradeOk within).trans balances⟩)
    ⟨electra, rfl, rfl⟩ ok (.inl early)
  exact .of_data validators balances

/-- A slot, with its epoch and upgrades, owes nothing to a voter that no consolidation drains. -/
private theorem owed_slot {i : ValidatorIndex} {s t : ForkedBeaconState preset}
    -- The slot takes `s` to `t`.
    (ok : advanceSlotAcross config checks s = .ok t)
    -- It starts at Electra or later, and ends before PQ.
    (electra : .pectra ≤ s.fork) (early : t.fork < .pq)
    -- The registry is within its limit.
    (within : s.state.RegistryWithinLimit)
    -- At the end of an epoch, the validator voted in time and no consolidation drains it.
    (duty : (s.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (∀ (altair : .altair ≤ s.fork) (v : Validator),
        s.state.validators.data[i.toNat]? = some v →
        isEligibleValidator (getPreviousEpoch s.state) v = .ok true →
        ∃ flags, (s.state.previousEpochParticipation altair).data[i.toNat]? = some flags ∧
          hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = true) ∧
      ∀ (electra : .pectra ≤ s.fork),
        ∀ consolidation ∈ (s.state.pendingConsolidations electra).data,
          consolidation.sourceIndex ≠ i) : BalanceOwed i s t [] := by
  obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
  have last := owed_upgrades (i := i) upgraded electra early
  obtain ⟨fork, state⟩ := s
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  obtain ⟨writes, cached⟩ := processSlot_ok run.cachedOk
  have one : BalanceOwed i ⟨fork, state⟩ ⟨fork, run.cached⟩ [] := by
    rw [cached]
    exact .of_data rfl rfl
  have two : BalanceOwed i ⟨fork, run.cached⟩ ⟨fork, run.epoched⟩ [] := by
    have epoched := run.epochedOk
    by_cases boundary : run.next % preset.SLOTS_PER_EPOCH = 0
    · rw [processEpochIfLastSlot_of_boundary boundary] at epoched
      have ends : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        rw [← run.next_toNat, ← UInt64.toNat_mod, boundary]
        rfl
      obtain ⟨voted, unsourced⟩ := duty ends
      have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
      refine owed_epoch altair epoched ?_ ?_ ?_
      · rw [cached]; exact within
      · rw [cached]; exact voted altair
      · rw [cached]; exact unsourced
    · rw [processEpochIfLastSlot_of_inside boundary] at epoched
      rw [← Except.ok.inj epoched]
      exact .refl _ _
  have three : BalanceOwed i ⟨fork, run.epoched⟩ ⟨fork, run.result⟩ [] := .of_data rfl rfl
  simpa using one.trans (two.trans (three.trans last))

/-! ## One block -/

/-- The withdrawal step takes from a validator at most the charged withdrawals that name it. -/
private theorem owed_withdrawals {i : ValidatorIndex}
    -- The index names no builder.
    (notBuilder : isBuilderIndex i = false)
    -- The fork is Capella or later.
    {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- The withdrawal step takes `s` to `t`.
    (computed : processWithdrawals s capella payload = .ok t) {charged : List Withdrawal}
    -- A parent without its payload, from Gloas, charges none; else the expected ones are charged.
    (chargedEq : ((∃ gloas : .glamsterdam ≤ fork, isParentBlockFull s gloas = false) ∧
        charged = []) ∨
      ∃ expected : ExpectedWithdrawals, getExpectedWithdrawals s capella = .ok expected ∧
        charged = expected.withdrawals.toList) :
    -- The step owes the validator at most the charged withdrawals.
    BalanceOwed i ⟨fork, s⟩ ⟨fork, t⟩ charged := by
  rcases chargedEq with ⟨⟨gloas, empty⟩, rfl⟩ | ⟨expected, expectedOk, rfl⟩
  · rw [processWithdrawals_of_parentEmpty payload gloas empty] at computed
    cases computed
    exact .refl _ _
  have validators := processWithdrawals_validators computed
  refine fun matched => ⟨(frame_processWithdrawals computed).balancesMatch matched,
    fun v found => ⟨v, by dsimp only; rw [validators]; exact found, rfl, id, id, fun _ _ => ?_⟩⟩
  cases held : s.balances.data[i.toNat]? with
  | none => simp [actualBalanceAt, held]
  | some balance =>
    rcases processWithdrawals_balance_any_fork computed with ⟨-, same⟩ | ⟨expected', found', fall⟩
    · subst same
      exact Nat.le_add_right _ _
    cases expectedOk.symm.trans found'
    have value := (fall (.inr notBuilder) held).2
    have total : withdrawnFrom expected.withdrawals i =
        withdrawnFor i expected.withdrawals.toList := rfl
    simp only [actualBalanceAt, held, value, Option.map_some, Option.getD_some]
    omega

/-- A block takes from a validator that signs its seats at most the withdrawals it charges. -/
private theorem owed_block {i : ValidatorIndex}
    -- The index names no builder.
    (notBuilder : isBuilderIndex i = false)
    -- The fork is from Electra to Heze.
    (electra : .pectra ≤ fork) (early : fork < .pq) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `s` to `t`.
    (computed : processBlock config checks engine s block = .ok t) {charged : List Withdrawal}
    -- The block charges none on a parent without its payload, or what it expects after its header.
    (chargedEq : ∀ input : StateBeforeOperationsRun config checks engine s block,
      ((∃ gloas : .glamsterdam ≤ fork, isParentBlockFull input.headed gloas = false) ∧
          charged = []) ∨
        ∃ expected : ExpectedWithdrawals,
          getExpectedWithdrawals input.headed (Nat.le_trans (by decide) electra) = .ok expected ∧
            charged = expected.withdrawals.toList)
    -- The registry holds `old` at the index.
    {old : Validator} (atOld : s.validators.data[i.toNat]? = some old)
    -- Each seat of the current sync committee with the validator's key has its bit set.
    (signed : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      ∀ member ∈ ((s.currentSyncCommittee altair).value.pubkeys.toArray.zip
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
        member.1 = old.pubkey → member.2 = true) :
    -- The block owes the validator at most the charged withdrawals.
    BalanceOwed i ⟨fork, s⟩ ⟨fork, t⟩ charged := by
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have altair : .altair ≤ fork ∧ fork < .pq := ⟨Nat.le_trans (by decide) electra, early⟩
  have committee := processBlock_currentSyncCommittee altair computed
  have keys := (frame_processBlock computed).pubkeysPrefix
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have still : ∀ {a b : BeaconState preset fork}, b.validators = a.validators →
      b.balances = a.balances → BalanceOwed i ⟨fork, a⟩ ⟨fork, b⟩ [] :=
    fun validators balances => .of_data (by rw [validators]) (by rw [balances])
  have one : BalanceOwed i ⟨fork, s⟩ ⟨fork, run.input.parented⟩ [] := by
    by_cases gloas : .glamsterdam ≤ fork
    · have ok := run.input.parentedOk gloas
      exact .of_held (frame_processParentExecutionPayload ok).pubkeysPrefix
        (held_processParentExecutionPayload ok)
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _ _
  have two : BalanceOwed i ⟨fork, run.input.parented⟩ ⟨fork, run.input.headed⟩ [] := by
    obtain ⟨_, -, headed⟩ := processBlockHeader_eq run.input.headedOk
    rw [headed]
    exact still rfl rfl
  obtain ⟨execution, executed⟩ := processBlockExecution_ok
    (run.input.executedOk (Nat.le_trans (by decide) electra))
  have three := owed_withdrawals notBuilder (execution.withdrawnOk capella) (chargedEq run.input)
  have four : BalanceOwed i ⟨fork, execution.withdrawn⟩ ⟨fork, run.input.executed⟩ [] := by
    rw [executed]
    exact still rfl rfl
  have five : BalanceOwed i ⟨fork, run.input.executed⟩ ⟨fork, run.input.revealed⟩ [] := by
    obtain ⟨_, revealed⟩ := processRandao_eq run.input.revealedOk
    rw [revealed]
    exact still rfl rfl
  have six : BalanceOwed i ⟨fork, run.input.revealed⟩ ⟨fork, run.input.voted⟩ [] := by
    by_cases vote : fork < .hegota
    · have rest := (processEth1Data_eq (run.input.votedOk vote)).2.2
      exact still (by rw [← rest]) (by rw [← rest])
    · rw [run.input.votedSkipped (Nat.le_of_not_lt vote)]
      exact .refl _ _
  have seven : BalanceOwed i ⟨fork, run.input.result⟩ ⟨fork, run.operated⟩ [] :=
    .of_held (frame_processOperations run.operatedOk).pubkeysPrefix
      (held_processOperations run.operatedOk)
  have synced := run.syncedOk altair
  have kept := processSyncAggregate_kept synced
  have eight : BalanceOwed i ⟨fork, run.operated⟩ ⟨fork, run.synced⟩ [] := by
    refine .of_held (frame_processSyncAggregate synced).pubkeysPrefix
      (held_syncAggregate synced fun v found => ?_)
    obtain ⟨u, atU, key⟩ := validators_getElem?_of_validatorKeys_prefix keys atOld
    have atV : run.synced.validators.data[i.toNat]? = some v := by rw [kept.1]; exact found
    cases Option.some.inj (atU.symm.trans atV)
    have same : run.operated.currentSyncCommittee altair = s.currentSyncCommittee altair := by
      rw [← kept.2]
      exact committee
    rw [key, same]
    exact signed altair
  simpa using one.trans (two.trans (three.trans (four.trans (five.trans
    (six.trans (seven.trans eight))))))

/-! ## A whole run -/

/-- From Electra to Heze, a validator doing its duty loses balance only to its own withdrawals.

Those are the withdrawals that the run charges to it. -/
theorem Run.actualBalanceAt_le_add_withdrawals_of_duty {x y : ForkedBeaconState preset}
    -- The run from `x` to `y`.
    (run : Run config checks x y)
    -- The run starts at Electra or later, and ends before PQ.
    (electra : .pectra ≤ x.fork) (early : y.fork < .pq)
    -- The start has a balance for each validator, and the end registry is within its limit.
    (matched : BalancesMatch x.state) (within : y.state.RegistryWithinLimit)
    -- The index `i` names a validator, not a builder.
    {i : ValidatorIndex} (notBuilder : isBuilderIndex i = false) {v w : Validator}
    -- The index holds `v` at the start.
    (atStart : x.state.validators.data[i.toNat]? = some v)
    -- The index holds `w` at the end.
    (atEnd : y.state.validators.data[i.toNat]? = some w)
    -- The validator is not slashed at the end.
    (unslashed : w.slashed = false)
    -- It has compounding credentials at the end only if it had them at the start.
    (unswitched : hasCompoundingWithdrawalCredential w = true →
      hasCompoundingWithdrawalCredential v = true)
    -- At the last slot of each epoch of the run:
    (duty : ∀ {a b : ForkedBeaconState preset} (ok : advanceSlotAcross config checks a = .ok b),
      run.Contains (.slot ok) →
      (a.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      -- If it had to vote in the previous epoch, the chain has its timely source and target flags.
      (∀ (altair : .altair ≤ a.fork) (u : Validator),
        a.state.validators.data[i.toNat]? = some u →
        isEligibleValidator (getPreviousEpoch a.state) u = .ok true →
        ∃ flags, (a.state.previousEpochParticipation altair).data[i.toNat]? = some flags ∧
          hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = true) ∧
      -- And no pending consolidation moves its balance to another validator.
      ∀ (later : .pectra ≤ a.fork),
        ∀ consolidation ∈ (a.state.pendingConsolidations later).data,
          consolidation.sourceIndex ≠ i)
    -- In each block of the run, each sync committee seat with its key has its bit set.
    (signed : ∀ {fork : Base.Fork} {before after : BeaconState preset fork}
      (engine : ExecutionEngine preset fork) (block : SignedBeaconBlock preset fork)
      (due : upgradeDue config ⟨fork, before⟩ = false)
      (ok : applySignedBlock config checks engine before block true = .ok after),
      run.Contains (.block engine block due ok) →
      ∀ (altair : .altair ≤ fork ∧ fork < .pq),
        ∀ member ∈ ((before.currentSyncCommittee altair).value.pubkeys.toArray.zip
          (block.message.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
          member.1 = v.pubkey → member.2 = true) :
    -- The balance falls by no more than the withdrawals that the run charges to the validator.
    actualBalanceAt x i.toNat ≤ actualBalanceAt y i.toNat +
        (((run.stepList Step.chargedWithdrawals).filter (·.validatorIndex = i)).map
          (·.amount.toNat)).sum ∧
      -- Each of them is charged by a block of the run.
      ∀ withdrawal ∈ run.stepList Step.chargedWithdrawals, withdrawal.validatorIndex = i →
        ∃ (fork : Base.Fork) (before after : BeaconState preset fork)
          (engine : ExecutionEngine preset fork) (block : SignedBeaconBlock preset fork)
          (due : upgradeDue config ⟨fork, before⟩ = false)
          (ok : applySignedBlock config checks engine before block true = .ok after)
          (input : StateBeforeOperationsRun config checks engine before block.message)
          (u : Validator),
          run.Contains (.block engine block due ok) ∧
          withdrawal ∈ (Step.block engine block due ok).chargedWithdrawals ∧
          -- It pays the address in the credentials that the validator has at that block.
          input.headed.validators.data[i.toNat]? = some u ∧
          withdrawal.address = credentialAddress u.withdrawalCredentials := by
  suffices whole : BalanceOwed i x y (run.stepList Step.chargedWithdrawals) ∧
      ∀ withdrawal ∈ run.stepList Step.chargedWithdrawals, withdrawal.validatorIndex = i →
        ∃ (fork : Base.Fork) (before after : BeaconState preset fork)
          (engine : ExecutionEngine preset fork) (block : SignedBeaconBlock preset fork)
          (due : upgradeDue config ⟨fork, before⟩ = false)
          (ok : applySignedBlock config checks engine before block true = .ok after)
          (input : StateBeforeOperationsRun config checks engine before block.message)
          (u : Validator),
          run.Contains (.block engine block due ok) ∧
          withdrawal ∈ (Step.block engine block due ok).chargedWithdrawals ∧
          input.headed.validators.data[i.toNat]? = some u ∧
          withdrawal.address = credentialAddress u.withdrawalCredentials by
    obtain ⟨owed, paid⟩ := whole
    obtain ⟨-, held⟩ := owed matched
    obtain ⟨w', atW, -, -, -, balance⟩ := held v atStart
    cases Option.some.inj (atEnd.symm.trans atW)
    exact ⟨balance unslashed unswitched, paid⟩
  clear unswitched unslashed atEnd
  induction run with
  | nil => exact ⟨.refl _ _, fun _ member => by cases member⟩
  | @snoc m z pre step ih =>
    have forks : m.fork ≤ z.fork := step.chainStep.fork_le
    have size := (Run.snoc .nil step).validators_size_le
    have withinM : m.state.RegistryWithinLimit := Nat.le_trans size within
    obtain ⟨owed, paid⟩ := ih (Nat.lt_of_le_of_lt forks early) withinM
      (fun ok member => duty ok (.earlier member step))
      (fun engine block due ok member => signed engine block due ok (.earlier member step))
    have electraM : .pectra ≤ m.fork :=
      Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    simp only [Run.stepList, List.mem_append]
    cases step with
    | slot ok =>
      have more := owed_slot ok electraM early withinM (duty ok (.last pre _))
      refine ⟨by simpa [Step.chargedWithdrawals] using owed.trans more,
        fun withdrawal member named => ?_⟩
      rcases member with member | member
      · obtain ⟨fork, before, after, engine, block, due, ok, input, u, inRun, rest⟩ :=
          paid withdrawal member named
        exact ⟨fork, before, after, engine, block, due, ok, input, u, .earlier inRun _, rest⟩
      · simp [Step.chargedWithdrawals] at member
    | @block f a b engine block due ok =>
      obtain ⟨-, held⟩ := owed matched
      obtain ⟨u, atU, key, -⟩ := held v atStart
      have asks := signed engine block due ok (.last pre _)
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have capella : .shapella ≤ f := Nat.le_trans (by decide) electraM
      have more := owed_block notBuilder electraM early blockRun.processedOk
        (fun input => Step.chargedWithdrawals_block (due := due) (ok := ok) capella input) atU
        fun altair member inside same => asks altair member inside (same.trans key)
      refine ⟨owed.trans more, fun withdrawal member named => ?_⟩
      rcases member with member | member
      · obtain ⟨fork, before, after, engine, block, due, ok, input, u, inRun, rest⟩ :=
          paid withdrawal member named
        exact ⟨fork, before, after, engine, block, due, ok, input, u, .earlier inRun _, rest⟩
      · obtain ⟨processRun, -⟩ := processBlock_ok blockRun.processedOk
        rcases Step.chargedWithdrawals_block (due := due) (ok := ok) capella processRun.input with
          ⟨-, empty⟩ | ⟨expected, found, listed⟩
        · rw [empty] at member
          cases member
        rw [listed] at member
        rcases getExpectedWithdrawals_address found withdrawal (Array.mem_toList_iff.mp member)
          with ⟨-, builder⟩ | ⟨z, located, address, -⟩
        · rw [named, notBuilder] at builder
          cases builder
        rw [named] at located
        exact ⟨f, a, _, engine, block, due, ok, processRun.input, z, .last pre _,
          by rw [listed]; exact member, getValidator_eq_ok_iff.mp located, address⟩

end EthLib.Consensus
