module

public import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# Proofs: the epoch transition and the payload availability bits

From Gloas, each slot clears the availability bit of the payload of the next slot.

The epoch transition neither reads nor writes these bits, and it keeps the slot.

So the clearing and the epoch transition commute, with the same errors in both orders.

Each step of the epoch transition commutes with a change of the bits, and so does their fold.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- The state with other payload availability bits. -/
private def withAvailability
    (availability : Since .glamsterdam fork (ExecutionPayloadAvailability preset))
    (state : BeaconState preset fork) : BeaconState preset fork :=
  { state with executionPayloadAvailability := availability }

variable {bits : Since .glamsterdam fork (ExecutionPayloadAvailability preset)}
  {s : BeaconState preset fork}

private theorem except_map_ite {ε α β : Type} (f : α → β) (c : Prop) [Decidable c]
    (x y : Except ε α) :
    f <$> (if c then x else y) = if c then f <$> x else f <$> y := by
  split <;> rfl

private theorem except_map_dite {ε α β : Type} (f : α → β) (c : Prop) [Decidable c]
    (x : c → Except ε α) (y : ¬c → Except ε α) :
    f <$> (if h : c then x h else y h) = if h : c then f <$> x h else f <$> y h := by
  split <;> rfl

private theorem liftAccessor_map {α β : Type} (f : α → β) (x : Except AccessorError α) :
    liftAccessor (f <$> x) = f <$> liftAccessor x := by
  cases x <;> rfl

private theorem setBalance_withAvailability {i : ValidatorIndex} {b : Gwei} :
    (withAvailability bits s).setBalance i b = withAvailability bits <$> s.setBalance i b := by
  unfold BeaconState.setBalance
  by_cases h : i.toNat < s.balances.data.size <;> simp [h, withAvailability] <;> rfl

private theorem setValidator_withAvailability {i : ValidatorIndex} {v : Validator} :
    (withAvailability bits s).setValidator i v = withAvailability bits <$> s.setValidator i v := by
  unfold BeaconState.setValidator
  by_cases h : i.toNat < s.validators.data.size <;> simp [h, withAvailability] <;> rfl

private theorem setValidatorAt_withAvailability {i : Nat} {v : Validator} :
    (withAvailability bits s).setValidatorAt i v =
      withAvailability bits <$> s.setValidatorAt i v := by
  unfold BeaconState.setValidatorAt
  by_cases h : i < s.validators.data.size <;> simp [h, withAvailability, map_bind] <;> rfl

private theorem increaseBalance_withAvailability {i : ValidatorIndex} {d : Gwei} :
    increaseBalance (withAvailability bits s) i d =
      withAvailability bits <$> increaseBalance s i d := by
  simp only [increaseBalance, map_bind, setBalance_withAvailability]
  rfl

private theorem decreaseBalance_withAvailability {i : ValidatorIndex} {d : Gwei} :
    decreaseBalance (withAvailability bits s) i d =
      withAvailability bits <$> decreaseBalance s i d := by
  simp only [decreaseBalance, map_bind, setBalance_withAvailability]
  rfl

private theorem computeExitEpochAndUpdateChurn_withAvailability {config : Config}
    {electra : .pectra ≤ fork} {b : Gwei} :
    computeExitEpochAndUpdateChurn config (withAvailability bits s) electra b =
      Prod.map (withAvailability bits) id <$>
        computeExitEpochAndUpdateChurn config s electra b := by
  simp only [computeExitEpochAndUpdateChurn, map_bind, map_pure]
  rfl

private theorem exitEpochAndUpdateChurnAtFork_withAvailability {config : Config} {b : Gwei} :
    exitEpochAndUpdateChurnAtFork config (withAvailability bits s) b =
      Prod.map (withAvailability bits) id <$> exitEpochAndUpdateChurnAtFork config s b := by
  unfold exitEpochAndUpdateChurnAtFork
  split
  · exact computeExitEpochAndUpdateChurn_withAvailability
  · simp only [map_bind, map_pure]
    rfl

private theorem initiateValidatorExit_withAvailability {config : Config} {i : ValidatorIndex} :
    initiateValidatorExit config (withAvailability bits s) i =
      withAvailability bits <$> initiateValidatorExit config s i := by
  simp only [initiateValidatorExit, map_bind, exitEpochAndUpdateChurnAtFork_withAvailability,
    bind_map_left, except_map_ite, map_pure, Prod.map_fst, Prod.map_snd, id,
    setValidator_withAvailability]
  rfl

private theorem foldlM_withAvailability {α ε : Type}
    {f : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (h : ∀ s x, f (withAvailability bits s) x =
      withAvailability bits <$> f s x) (xs : List α) (s : BeaconState preset fork) :
    xs.foldlM f (withAvailability bits s) = withAvailability bits <$> xs.foldlM f s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldlM_cons, h, bind_map_left, ih, map_bind]

private theorem weighJustificationAndFinalization_withAvailability {t p c : Gwei} :
    weighJustificationAndFinalization (withAvailability bits s) t p c =
      withAvailability bits <$> weighJustificationAndFinalization s t p c := by
  simp only [weighJustificationAndFinalization, map_bind, map_pure]
  rfl

private theorem processJustificationAndFinalization_withAvailability :
    processJustificationAndFinalization (withAvailability bits s) =
      withAvailability bits <$> processJustificationAndFinalization s := by
  unfold processJustificationAndFinalization processJustificationAndFinalizationAltair
  split
  · simp only [map_bind, map_pure, except_map_ite,
      weighJustificationAndFinalization_withAvailability]
    rfl
  · simp only [map_bind, map_pure, except_map_ite,
      weighJustificationAndFinalization_withAvailability]
    rfl

private theorem processInactivityUpdates_withAvailability {config : Config}
    {altair : .altair ≤ fork} :
    processInactivityUpdates config (withAvailability bits s) altair =
      withAvailability bits <$> processInactivityUpdates config s altair := by
  simp only [processInactivityUpdates, map_bind, map_pure, except_map_ite]
  rfl

private theorem applyDeltas_withAvailability {r q : Array Gwei} {i : Nat} :
    applyDeltas r q (withAvailability bits s) i =
      withAvailability bits <$> applyDeltas r q s i := by
  simp only [applyDeltas, ← liftAccessor_map, map_bind, increaseBalance_withAvailability,
    decreaseBalance_withAvailability, bind_map_left]

private theorem applyAllDeltas_withAvailability {d : RewardsAndPenalties} :
    applyAllDeltas (withAvailability bits s) d = withAvailability bits <$> applyAllDeltas s d :=
  foldlM_withAvailability (f := applyDeltas d.rewards d.penalties)
    (fun _ _ => applyDeltas_withAvailability) _ s

private theorem processRewardsAndPenalties_withAvailability {config : Config} :
    processRewardsAndPenalties config (withAvailability bits s) =
      withAvailability bits <$> processRewardsAndPenalties config s := by
  unfold processRewardsAndPenalties
  simp only [map_bind, map_pure, except_map_ite, except_map_dite,
    foldlM_withAvailability (f := applyAllDeltas) (fun _ _ => applyAllDeltas_withAvailability),
    applyAllDeltas_withAvailability]
  rfl

private theorem updateRegistryEntry_withAvailability {config : Config} {i : Nat} :
    updateRegistryEntry config (withAvailability bits s) i =
      withAvailability bits <$> updateRegistryEntry config s i := by
  simp only [updateRegistryEntry, map_bind, map_pure, setValidatorAt_withAvailability,
    liftAccessor_map, bind_map_left, except_map_ite, initiateValidatorExit_withAvailability]
  rfl

private theorem activateValidator_withAvailability {i : ValidatorIndex} :
    activateValidator (withAvailability bits s) i =
      withAvailability bits <$> activateValidator s i := by
  simp only [activateValidator, map_bind, setValidator_withAvailability, liftAccessor_map]
  rfl

private theorem updateRegistryEntryElectra_withAvailability {config : Config} {e : Epoch}
    {i : Nat} :
    updateRegistryEntryElectra config e (withAvailability bits s) i =
      withAvailability bits <$> updateRegistryEntryElectra config e s i := by
  simp only [updateRegistryEntryElectra, map_bind, map_pure, setValidatorAt_withAvailability,
    liftAccessor_map, except_map_ite, initiateValidatorExit_withAvailability]
  rfl

private theorem processRegistryUpdates_withAvailability {config : Config} :
    processRegistryUpdates config (withAvailability bits s) =
      withAvailability bits <$> processRegistryUpdates config s := by
  unfold processRegistryUpdates
  simp only [map_bind, except_map_ite, bind_map_left,
    foldlM_withAvailability (f := updateRegistryEntryElectra _ _)
      (fun _ _ => updateRegistryEntryElectra_withAvailability),
    foldlM_withAvailability (f := updateRegistryEntry _)
      (fun _ _ => updateRegistryEntry_withAvailability),
    foldlM_withAvailability (f := activateValidator)
      (fun _ _ => activateValidator_withAvailability)]
  rfl

private theorem applySlashingPenalty_withAvailability {t b : Gwei} {i : Nat} :
    applySlashingPenalty (withAvailability bits s) t b i =
      withAvailability bits <$> applySlashingPenalty s t b i := by
  simp only [applySlashingPenalty, map_bind, map_pure, decreaseBalance_withAvailability,
    liftAccessor_map, except_map_ite]
  rfl

private theorem applySlashingPenaltyElectra_withAvailability {p : Gwei} {i : Nat} :
    applySlashingPenaltyElectra (withAvailability bits s) p i =
      withAvailability bits <$> applySlashingPenaltyElectra s p i := by
  simp only [applySlashingPenaltyElectra, map_bind, map_pure, decreaseBalance_withAvailability,
    liftAccessor_map, except_map_ite]
  rfl

private theorem processSlashings_withAvailability :
    processSlashings (withAvailability bits s) = withAvailability bits <$> processSlashings s := by
  simp only [processSlashings, map_bind, except_map_ite,
    foldlM_withAvailability (f := fun st i => applySlashingPenaltyElectra st _ i)
      (fun _ _ => applySlashingPenaltyElectra_withAvailability),
    foldlM_withAvailability (f := fun st i => applySlashingPenalty st _ _ i)
      (fun _ _ => applySlashingPenalty_withAvailability)]
  rfl

private theorem processEth1DataReset_withAvailability {before : fork < .heze} :
    processEth1DataReset before (withAvailability bits s) =
      withAvailability bits <$> processEth1DataReset before s := by
  simp only [processEth1DataReset, map_bind, map_pure, except_map_ite]
  rfl

private theorem updateEffectiveBalance_withAvailability {i : Nat} :
    updateEffectiveBalance (withAvailability bits s) i =
      withAvailability bits <$> updateEffectiveBalance s i := by
  simp only [updateEffectiveBalance, map_bind, setValidatorAt_withAvailability, liftAccessor_map]
  rfl

private theorem processEffectiveBalanceUpdates_withAvailability :
    processEffectiveBalanceUpdates (withAvailability bits s) =
      withAvailability bits <$> processEffectiveBalanceUpdates s :=
  foldlM_withAvailability (f := updateEffectiveBalance)
    (fun _ _ => updateEffectiveBalance_withAvailability) _ s

private theorem processSlashingsReset_withAvailability :
    processSlashingsReset (withAvailability bits s) =
      withAvailability bits <$> processSlashingsReset s := by
  simp only [processSlashingsReset, map_bind, map_pure]
  rfl

private theorem processRandaoMixesReset_withAvailability :
    processRandaoMixesReset (withAvailability bits s) =
      withAvailability bits <$> processRandaoMixesReset s := by
  simp only [processRandaoMixesReset, map_bind, map_pure]
  rfl

private theorem processHistoricalRootsUpdate_withAvailability {before : fork < .shapella} :
    processHistoricalRootsUpdate (withAvailability bits s) before =
      withAvailability bits <$> processHistoricalRootsUpdate s before := by
  simp only [processHistoricalRootsUpdate, map_bind, map_pure, except_map_ite]
  rfl

private theorem processHistoricalSummariesUpdate_withAvailability {capella : .shapella ≤ fork} :
    processHistoricalSummariesUpdate (withAvailability bits s) capella =
      withAvailability bits <$> processHistoricalSummariesUpdate s capella := by
  simp only [processHistoricalSummariesUpdate, map_bind, map_pure, except_map_ite,
    except_map_dite]
  rfl

private theorem processSyncCommitteeUpdates_withAvailability {altair : .altair ≤ fork} :
    processSyncCommitteeUpdates (withAvailability bits s) altair =
      withAvailability bits <$> processSyncCommitteeUpdates s altair := by
  simp only [processSyncCommitteeUpdates, map_bind, map_pure, except_map_ite]
  rfl

private theorem addValidatorToRegistry_withAvailability {k : Cryptography.Bls.BLSPubkey}
    {w : Bytes32} {m : Gwei} :
    addValidatorToRegistry (withAvailability bits s) k w m =
      withAvailability bits <$> addValidatorToRegistry s k w m := by
  unfold addValidatorToRegistry addValidatorToRegistryAltair
  split
  · simp only [← liftAccessor_map, map_bind, map_pure]
    rfl
  · simp only [map_bind, except_map_dite]
    rfl

private theorem applyPendingDeposit_withAvailability {config : Config} {checks : SignatureChecks}
    {d : PendingDeposit} :
    applyPendingDeposit config checks (withAvailability bits s) d =
      withAvailability bits <$> applyPendingDeposit config checks s d := by
  have validators : (withAvailability bits s).validators = s.validators := rfl
  unfold applyPendingDeposit
  rw [validators]
  cases Array.findIdx? (fun x => x.pubkey == d.pubkey) s.validators.data
  · simp only [map_bind, map_pure, except_map_ite, addValidatorToRegistry_withAvailability]
  · simp only [← liftAccessor_map, map_bind, increaseBalance_withAvailability]

private theorem passPendingDeposits_withAvailability {config : Config} {checks : SignatureChecks}
    {stop : PendingDeposit → Bool} {e : Epoch} {av : Gwei} (deposits : List PendingDeposit) :
    ∀ (s : BeaconState preset fork) (p : Gwei) (n : Nat) (post : Array PendingDeposit),
      passPendingDeposits config checks stop e av (withAvailability bits s) p n post deposits =
        (fun pass => ⟨{ pass.1 with state := withAvailability bits pass.1.state }, pass.2⟩) <$>
          passPendingDeposits config checks stop e av s p n post deposits := by
  induction deposits with
  | nil => intro s p n post; rfl
  | cons d rest ih =>
    intro s p n post
    simp only [passPendingDeposits, map_bind, map_pure, except_map_ite,
      applyPendingDeposit_withAvailability, bind_map_left, ih]
    rfl

private theorem processPendingDeposits_withAvailability {config : Config} {checks : SignatureChecks}
    {electra : .pectra ≤ fork} :
    processPendingDeposits config checks (withAvailability bits s) electra =
      withAvailability bits <$> processPendingDeposits config checks s electra := by
  simp only [processPendingDeposits, map_bind, map_pure, passPendingDeposits_withAvailability,
    bind_map_left, except_map_ite]
  rfl

private theorem passPendingConsolidations_withAvailability {e : Epoch}
    (pending : List PendingConsolidation) :
    ∀ s : BeaconState preset fork, passPendingConsolidations e (withAvailability bits s) pending =
      Prod.map (withAvailability bits) id <$> passPendingConsolidations e s pending := by
  induction pending with
  | nil => intro s; rfl
  | cons c rest ih =>
    intro s
    simp only [passPendingConsolidations, map_bind, map_pure, except_map_ite, ih, bind_map_left,
      decreaseBalance_withAvailability, increaseBalance_withAvailability, liftAccessor_map,
      Prod.map_fst, Prod.map_snd, id]
    rfl

private theorem processPendingConsolidations_withAvailability {electra : .pectra ≤ fork} :
    processPendingConsolidations (withAvailability bits s) electra =
      withAvailability bits <$> processPendingConsolidations s electra := by
  simp only [processPendingConsolidations, map_bind, map_pure,
    passPendingConsolidations_withAvailability, bind_map_left, Prod.map_fst, Prod.map_snd, id]
  rfl

private theorem processBuilderPendingPayments_withAvailability {gloas : .glamsterdam ≤ fork} :
    processBuilderPendingPayments (withAvailability bits s) gloas =
      withAvailability bits <$> processBuilderPendingPayments s gloas := by
  simp only [processBuilderPendingPayments, map_bind, map_pure]
  rfl

private theorem processProposerLookahead_withAvailability {fulu : .fusaka ≤ fork} :
    processProposerLookahead (withAvailability bits s) fulu =
      withAvailability bits <$> processProposerLookahead s fulu := by
  simp only [processProposerLookahead, map_bind, map_pure]
  rfl

private theorem processPtcWindow_withAvailability {gloas : .glamsterdam ≤ fork} :
    processPtcWindow (withAvailability bits s) gloas =
      withAvailability bits <$> processPtcWindow s gloas := by
  simp only [processPtcWindow, map_bind, map_pure]
  rfl

private theorem action_withAvailability {config : Config} {checks : SignatureChecks}
    (stage : EpochStage) :
    EpochStage.action config checks stage (withAvailability bits s) =
      withAvailability bits <$> EpochStage.action config checks stage s := by
  cases stage <;> simp only [EpochStage.action, except_map_dite, map_pure, liftAccessor_map,
    processJustificationAndFinalization_withAvailability, processInactivityUpdates_withAvailability,
    processRewardsAndPenalties_withAvailability, processRegistryUpdates_withAvailability,
    processSlashings_withAvailability, processEth1DataReset_withAvailability,
    processPendingDeposits_withAvailability, processPendingConsolidations_withAvailability,
    processBuilderPendingPayments_withAvailability, processEffectiveBalanceUpdates_withAvailability,
    processSlashingsReset_withAvailability, processRandaoMixesReset_withAvailability,
    processHistoricalSummariesUpdate_withAvailability,
    processHistoricalRootsUpdate_withAvailability,
    processSyncCommitteeUpdates_withAvailability, processProposerLookahead_withAvailability,
    processPtcWindow_withAvailability]
  case participation => rfl

/-- The epoch transition neither reads nor writes the payload availability bits, errors included. -/
theorem processEpoch_executionPayloadAvailability_update {config : Config}
    {checks : SignatureChecks} (state : BeaconState preset fork)
    (availability : Since .glamsterdam fork (ExecutionPayloadAvailability preset)) :
    processEpoch config checks { state with executionPayloadAvailability := availability } =
      (fun after => { after with executionPayloadAvailability := availability }) <$>
        processEpoch config checks state := by
  rw [processEpoch_eq_run, processEpoch_eq_run]
  exact foldlM_withAvailability (bits := availability)
    (f := fun s k => EpochStage.action config checks k s)
    (fun _ k => action_withAvailability k) _ state

/-- The epoch transition keeps the slot. -/
theorem processEpoch_slot {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) : after.slot = state.slot := by
  obtain ⟨_, justifiedOk, frame⟩ := processEpoch_frame computed
  exact frame.slot.trans (processJustificationAndFinalization_slot justifiedOk)

private theorem processNextPayloadAvailability_of_eq {s t : BeaconState preset fork}
    (slot : t.slot = s.slot)
    (same : t.executionPayloadAvailability = s.executionPayloadAvailability)
    (cleared : processNextPayloadAvailability s = .ok (withAvailability bits s)) :
    processNextPayloadAvailability t = .ok (withAvailability bits t) := by
  unfold processNextPayloadAvailability at *
  by_cases gloas : Fork.glamsterdam ≤ fork
  · simp only [gloas, ↓reduceDIte] at cleared ⊢
    have congr : liftAccessor (unsetNextPayloadAvailability t gloas) =
        (fun u => withAvailability u.executionPayloadAvailability t) <$>
          liftAccessor (unsetNextPayloadAvailability s gloas) := by
      simp only [unsetNextPayloadAvailability, slot, same, ← liftAccessor_map, map_bind, map_pure,
        withAvailability]
    rw [congr, cleared]
    rfl
  · simp only [gloas, ↓reduceDIte] at cleared ⊢
    have : bits = t.executionPayloadAvailability := funext fun late => absurd late gloas
    subst this
    rfl

/-- The epoch transition commutes with clearing the availability of the next payload.

The spec clears first, when it caches the slot; the left side clears after the epoch transition.

When the clearing succeeds, the two orders give the same state or the same error.

Before Gloas the clearing keeps the state, so this holds at every fork. -/
theorem processEpoch_bind_processNextPayloadAvailability {config : Config}
    {checks : SignatureChecks} {state cleared : BeaconState preset fork}
    (computed : processNextPayloadAvailability state = .ok cleared) :
    processEpoch config checks state >>= processNextPayloadAvailability =
      processEpoch config checks cleared := by
  obtain ⟨availability, rfl⟩ := processNextPayloadAvailability_ok computed
  rw [processEpoch_executionPayloadAvailability_update state availability]
  cases epoch : processEpoch config checks state with
  | error => rfl
  | ok after =>
    have kept : processEpoch config checks state =
        (fun after => { after with executionPayloadAvailability :=
          state.executionPayloadAvailability }) <$> processEpoch config checks state :=
      processEpoch_executionPayloadAvailability_update state state.executionPayloadAvailability
    rw [epoch] at kept
    have inner : after =
        { after with executionPayloadAvailability := state.executionPayloadAvailability } :=
      Except.ok.inj kept
    have same : after.executionPayloadAvailability = state.executionPayloadAvailability :=
      (congrArg (fun u : BeaconState preset fork => u.executionPayloadAvailability) inner).trans rfl
    exact processNextPayloadAvailability_of_eq (processEpoch_slot epoch) same computed

/-- The same holds with the epoch transition run only at the last slot of an epoch. -/
theorem processEpochIfLastSlot_bind_processNextPayloadAvailability {config : Config}
    {checks : SignatureChecks} {next : Slot} {state cleared : BeaconState preset fork}
    (computed : processNextPayloadAvailability state = .ok cleared) :
    processEpochIfLastSlot config checks next state >>= processNextPayloadAvailability =
      processEpochIfLastSlot config checks next cleared := by
  unfold processEpochIfLastSlot
  split
  · exact processEpoch_bind_processNextPayloadAvailability computed
  · exact computed

end EthLib.Consensus
