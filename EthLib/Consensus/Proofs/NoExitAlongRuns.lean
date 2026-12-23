module

public import EthLib.Consensus.Proofs.HonestRunSlotSteps
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.RegistryOutcomes
public import EthLib.Consensus.Proofs.Transition.SlashedFlags
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.Totality.SignersBeforeAltair

/-!
# Proofs: `NoExitAtBoundary` along honest Fulu-to-Heze runs and in the PQ upgrade epoch

On an honest run from Fulu before PQ without early ejections, the first registry decides it.

Unscheduled exits discharge `SignersAtEnds` and `SignersWithinActive` along the run.

In the PQ upgrade epoch, `NoExitAtBoundary` is decided by pre-upgrade activity and PQ registrations.

An epoch-end ejection breaks `NoExitAtBoundary` once an honest run reaches the assigned exit epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64 EthLib.Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Base.Fork}

/-! ### Honest blocks keep the registry -/

/-- An attestation from Altair keeps the validators. -/
private theorem attestation_validators {state after : BeaconState preset fork}
    (altair : .altair ≤ fork)
    {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    after.validators = state.validators := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have raised := increaseBalance_validators run.raisedOk
  rw [run.result_writes]
  refine raised.trans ?_
  rw [setEpochParticipation_eq]

/-- An empty list of operations keeps the state. -/
private theorem foldlM_nil_ok {α : Type} {f : BeaconState preset fork → α → Except TransitionError
      (BeaconState preset fork)} {items : Array α} {s t : BeaconState preset fork}
    (none : items = #[]) (ok : items.toList.foldlM f s = .ok t) : t = s := by
  subst none
  exact (Except.ok.inj ok).symm

/-- The operations of an honest block keep the validators, from Fulu to before PQ. -/
private theorem operations_validators {state input after : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    {parentSlot : Slot} (honest : HonestBlock config state key vrfSeed block)
    (fulu : .fusaka ≤ fork) (early : fork < .pq)
    (computed : processOperations config checks input block.body parentSlot = .ok after) :
    after.validators = input.validators := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) fulu
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) fulu
  have attested {items : List (Attestation preset fork)} {s t : BeaconState preset fork}
      (ok : items.foldlM (processAttestation config checks · parentSlot ·) s = .ok t) :
      t.validators = s.validators :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => b.validators = a.validators)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => attestation_validators altair ok) ok
  have noChange : block.body.credentialChanges = #[] := by
    unfold BeaconBlockBody.credentialChanges
    rw [dite_eq_left ⟨capella, early⟩]
    exact honest.changes ⟨capella, early⟩
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨run, rfl⟩ := processOperations_steps_of_gloas gloas computed
    rw [run.result_eq_changed, foldlM_nil_ok noChange run.changedOk,
      foldlM_nil_ok honest.voluntaryExits run.exitedOk, attested run.attestedOk,
      foldlM_nil_ok honest.attesterSlashings run.attesterSlashedOk,
      foldlM_nil_ok honest.proposerSlashings run.proposerSlashedOk]
  · obtain ⟨_, _, _, _, _, _, _, _, _, proposersOk, attestersOk, attestedOk, depositsOk, exitsOk,
      changesOk, requestsOk⟩ := processOperations_preGloas_folds (Nat.lt_of_not_le gloas) computed
    have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) fulu
    rw [dite_eq_left electra] at requestsOk
    obtain ⟨noDeposit, noWithdrawal, noConsolidation⟩ :=
      honest.requests ⟨electra, Nat.lt_of_not_le gloas⟩
    simp only [processExecutionRequests, noDeposit, noWithdrawal, noConsolidation,
      Array.foldlM_empty, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at requestsOk
    simp only [processBlsToExecutionChanges, noChange, Array.foldlM_empty, pure, Except.pure,
      Except.ok.injEq] at changesOk
    subst requestsOk changesOk
    rw [foldlM_nil_ok honest.voluntaryExits exitsOk,
      foldlM_nil_ok (honest.deposits_eq_empty_of_fusaka fulu _) depositsOk, attested attestedOk,
      foldlM_nil_ok honest.attesterSlashings attestersOk,
      foldlM_nil_ok honest.proposerSlashings proposersOk]

/-- The parent payload of an honest block keeps the validators, before PQ. -/
private theorem parent_validators {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} (early : fork < .pq) (gloas : .glamsterdam ≤ fork)
    (noRequest : (body.parentExecutionRequests gloas).isEmpty gloas = true)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    after.validators = state.validators := by
  rcases processParentExecutionPayload_ok computed with ⟨_, _, rfl⟩ | ⟨_, settled, _, _, _, _, _,
    _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, _,
    requestedOk, _, rfl⟩
  · rfl
  obtain ⟨deposits, withdrawals, consolidations, builders, exits, -, -⟩ :=
    ExecutionRequests.isEmpty_iff.mp noRequest
  rw [processParentVoluntaryExits_of_lt_pq early, Except.ok.injEq] at requestedOk
  subst requestedOk
  rw [foldlM_nil_ok exits exitsOk, foldlM_nil_ok builders buildersOk,
    foldlM_nil_ok consolidations consolidationsOk, foldlM_nil_ok withdrawals withdrawalsOk,
    foldlM_nil_ok deposits depositsOk]
  change settled.validators = state.validators
  rw [settleParentPayment_eq settledOk]

/-- An honest block keeps the validators, from Fulu to before PQ. -/
private theorem honestBlock_validators {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    (honest : HonestBlock config state key vrfSeed block)
    (fulu : .fusaka ≤ fork) (early : fork < .pq)
    (computed : processBlock config checks engine state block = .ok after) :
    after.validators = state.validators := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have first : input.validators = state.validators := by
    refine started.step_of (fun a b => b.validators = a.validators) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun gloas ok => parent_validators early gloas (honest.parentRequests gloas (.inl early)) ok)
      (fun ok => ?_) (fun _ ok => processBlockExecution_validators ok) (fun ok => ?_)
      (fun _ ok => ?_)
    · obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
      rfl
    · obtain ⟨_, rfl⟩ := processRandao_eq ok
      rfl
    · obtain ⟨-, -, rest⟩ := processEth1Data_eq ok
      rw [← rest]
  have middle := operations_validators honest fulu early operated
  have final : after.validators = last.validators := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      rfl
    · cases synced
      rfl
  exact final.trans (middle.trans first)

/-! ### Epoch transitions -/

/-- Each validator keeps its slashed flag, and its exit epoch stays or is set after an epoch. -/
private def Kept (bound : Epoch) (old new : Array Validator) : Prop :=
  ∀ (i : Nat) (v : Validator), old[i]? = some v →
    ∃ w, new[i]? = some w ∧ w.slashed = v.slashed ∧
      (w.exitEpoch = v.exitEpoch ∨ bound < w.exitEpoch)

private theorem Kept.refl (bound : Epoch) (old : Array Validator) : Kept bound old old :=
  fun _ v found => ⟨v, found, rfl, .inl rfl⟩

private theorem Kept.of_eq {bound : Epoch} {old new : Array Validator} (same : new = old) :
    Kept bound old new := same ▸ .refl bound old

private theorem Kept.trans {bound : Epoch} {one two three : Array Validator}
    (first : Kept bound one two) (second : Kept bound two three) : Kept bound one three := by
  intro i v found
  obtain ⟨w, foundW, slashedW, exitW⟩ := first i v found
  obtain ⟨u, foundU, slashedU, exitU⟩ := second i w foundW
  refine ⟨u, foundU, slashedU.trans slashedW, ?_⟩
  rcases exitU with same | late
  · rw [same]
    exact exitW
  · exact .inr late

/-- An update of effective balances keeps slashed flags and exit epochs. -/
private theorem kept_effective {bound : Epoch} {s t : BeaconState preset fork}
    (computed : processEffectiveBalanceUpdates s = .ok t) :
    Kept bound s.validators.data t.validators.data := by
  refine processEffectiveBalanceUpdates_induction
    (fun u => Kept bound s.validators.data u.validators.data) ?_ (.refl _ _) computed
  intro current index next held step
  refine held.trans ?_
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨old, found, _, _, balance, _, set⟩ := step
  have read := getValidatorAt_eq_ok_iff.mp found
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro i v foundV
  by_cases here : i = index
  · subst here
    obtain rfl : old = v := Option.some.inj (read.symm.trans foundV)
    refine ⟨{ old with effectiveBalance := balance }, ?_, rfl, .inl rfl⟩
    simp [BeaconState.putValidator, EthLib.Serialization.Ssz.RootedForkList.data_set]
  · refine ⟨v, ?_, rfl, .inl rfl⟩
    simpa [BeaconState.putValidator, EthLib.Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_ne _ (Ne.symm here)] using foundV

/-- Pending deposits keep every record of the registry, and may append records. -/
private theorem kept_deposits {bound : Epoch} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks s electra = .ok t) :
    Kept bound s.validators.data t.validators.data := by
  refine processPendingDeposits_of (config := config) (checks := checks)
    (fun a b => Kept bound a.validators.data b.validators.data) (fun _ => .refl _ _)
    (fun one two => one.trans two) ?_ (fun _ _ _ => .refl _ _) computed
  intro a b deposit applied
  rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _ _
  · exact .of_eq (congrArg (·.data) (increaseBalance_validators raised))
  · intro i v found
    refine ⟨v, ?_, rfl, .inl rfl⟩
    rw [addValidatorToRegistry_validators_eq_push added]
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    rw [Array.getElem?_push_lt inside]
    exact (Array.getElem?_eq_getElem inside).symm.trans found

/-- The stages of an epoch other than the registry updates keep exit epochs. -/
private theorem kept_trace {bound : Epoch} {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    EpochStage.registry ∉ stages → Kept bound s.validators.data t.validators.data := by
  induction trace with
  | nil => exact fun _ => .refl _ _
  | @cons k _ _ _ _ first _ ih =>
    intro absent
    refine Kept.trans ?_ (ih fun member => absent (List.mem_cons_of_mem _ member))
    have edge := EpochStage.action_cases.mp first
    by_cases special : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances
    · exact .of_eq (congrArg (·.data) (edge.validators_eq special))
    · cases k
      case registry => exact absurd (List.mem_cons_self ..) absent
      case pendingDeposits =>
        simp only [EpochStage.Edge] at edge
        by_cases electra : Fork.pectra ≤ fork
        · rw [dite_eq_left electra] at edge
          exact kept_deposits edge
        · rw [dite_eq_right electra] at edge
          exact .of_eq (by rw [edge])
      case effectiveBalances => exact kept_effective edge
      all_goals exact absurd ⟨nofun, nofun, nofun⟩ special

/-- The stages before the registry updates keep the validators and the slot. -/
private theorem head_eq {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards] s t) :
    t.validators = s.validators ∧ t.slot = s.slot := by
  cases trace with
  | cons one rest =>
  cases rest with
  | cons two rest =>
  cases rest with
  | cons three rest =>
  cases rest
  have one := EpochStage.action_cases.mp one
  have two := EpochStage.action_cases.mp two
  have three := EpochStage.action_cases.mp three
  exact ⟨(three.validators_eq ⟨nofun, nofun, nofun⟩).trans
      ((two.validators_eq ⟨nofun, nofun, nofun⟩).trans
        (one.validators_eq ⟨nofun, nofun, nofun⟩)),
    three.slot_eq.trans (two.slot_eq.trans one.slot_eq)⟩

private theorem currentEpoch_congr {s t : BeaconState preset fork} (same : t.slot = s.slot) :
    getCurrentEpoch t = getCurrentEpoch s := by
  unfold getCurrentEpoch
  rw [same]

/-- The registry updates before an epoch bound set no exit up to it, unless they eject. -/
private theorem kept_epoch {bound : Epoch} {s t : BeaconState preset fork}
    -- The fork is at least Electra.
    (electra : .pectra ≤ fork)
    -- No active unslashed validator is below `EJECTION_BALANCE` before the lookahead.
    (floor : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < bound.toNat →
      ∀ v ∈ s.validators.data, v.slashed = false → v.exitEpoch = FAR_FUTURE_EPOCH →
        isActiveValidator v (getCurrentEpoch s) = true →
          config.EJECTION_BALANCE < v.effectiveBalance)
    -- Epoch processing succeeds from `s` to `t`.
    (computed : processEpoch config checks s = .ok t) :
    -- Every unslashed validator keeps its exit epoch or moves it past `bound`.
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.slashed = false →
      ∃ w, t.validators.data[i]? = some w ∧ w.slashed = false ∧
        (w.exitEpoch = v.exitEpoch ∨ bound < w.exitEpoch) := by
  obtain ⟨ready, registered, before, updated, rest⟩ := processEpoch_registryCut computed
  obtain ⟨validators, slot⟩ := head_eq before
  obtain ⟨A, activation, outcomes⟩ := processRegistryUpdates_cases_of_electra electra updated
  rw [currentEpoch_congr slot] at activation
  obtain ⟨-, activation⟩ := computeActivationExitEpoch_ok_iff.mp activation
  intro i v found unslashed
  obtain ⟨w, foundW, outcome⟩ := outcomes i v (by rw [validators]; exact found)
  have middle : w.slashed = false ∧ (w.exitEpoch = v.exitEpoch ∨ bound < w.exitEpoch) := by
    unfold ElectraRegistry.Outcome at outcome
    rw [currentEpoch_congr slot] at outcome
    rcases outcome with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨_, active, low, unset, x, y, rfl, _, late⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact ⟨unslashed, .inl rfl⟩
    · exact ⟨unslashed, .inl rfl⟩
    · refine ⟨unslashed, .inr ?_⟩
      by_cases soon : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < bound.toNat
      · have high := floor soon v (Array.mem_of_getElem? found) unslashed unset active
        exact absurd low (UInt64.not_le.mpr high)
      · rw [UInt64.lt_iff_toNat_lt]
        rw [UInt64.le_iff_toNat_le] at late
        change bound.toNat < x.toNat
        omega
    · exact ⟨unslashed, .inl rfl⟩
    · exact ⟨unslashed, .inl rfl⟩
  obtain ⟨u, foundU, slashedU, exitU⟩ :=
    kept_trace (bound := bound) rest (by decide) i w foundW
  refine ⟨u, foundU, slashedU.trans middle.1, ?_⟩
  rcases exitU with same | late
  · rw [same]
    exact middle.2
  · exact .inr late

/-! ### Slot steps and honest runs -/

/-- Unslashed validators stay unslashed, and an exit epoch up to the bound was already set. -/
private def Moved (bound : Epoch) (old new : Array Validator) : Prop :=
  (∀ (i : Nat) (v : Validator), old[i]? = some v → v.slashed = false →
    ∃ w, new[i]? = some w ∧ w.slashed = false) ∧
  ∀ (i : Nat) (w : Validator), new[i]? = some w → w.slashed = false →
    bound < w.exitEpoch ∨
      ∃ v, old[i]? = some v ∧ v.slashed = false ∧ w.exitEpoch = v.exitEpoch

private theorem Moved.refl (bound : Epoch) (old : Array Validator) : Moved bound old old :=
  ⟨fun _ v found clean => ⟨v, found, clean⟩, fun _ w found clean => .inr ⟨w, found, clean, rfl⟩⟩

private theorem Moved.trans {bound : Epoch} {one two three : Array Validator}
    (first : Moved bound one two) (second : Moved bound two three) : Moved bound one three := by
  refine ⟨fun i v found clean => ?_, fun i w found clean => ?_⟩
  · obtain ⟨w, foundW, cleanW⟩ := first.1 i v found clean
    exact second.1 i w foundW cleanW
  · rcases second.2 i w found clean with late | ⟨v, foundV, cleanV, same⟩
    · exact .inl late
    · rw [same]
      exact first.2 i v foundV cleanV

/-- The ejection floor at one slot step, for an epoch bound. -/
private def Floor (config : Config) (bound : Epoch) (before : ForkedBeaconState preset) : Prop :=
  (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    (getCurrentEpoch before.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < bound.toNat →
    ∀ v ∈ before.state.validators.data, v.slashed = false → v.exitEpoch = FAR_FUTURE_EPOCH →
      isActiveValidator v (getCurrentEpoch before.state) = true →
        config.EJECTION_BALANCE < v.effectiveBalance

private theorem lt_far {epoch : Epoch} (notFar : epoch ≠ FAR_FUTURE_EPOCH) :
    epoch < FAR_FUTURE_EPOCH := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have different : epoch.toNat ≠ FAR_FUTURE_EPOCH.toNat :=
    fun same => notFar (UInt64.toNat_inj.mp same)
  have := epoch.toNat_lt
  rw [UInt64.lt_iff_toNat_lt]
  omega

/-- From Electra to before PQ, the upgrades of a slot keep the registry. -/
private theorem upgrades_validators {m n : ForkedBeaconState preset} (electra : .pectra ≤ m.fork)
    (early : n.fork < .pq) (computed : processUpgrades config checks m = .ok n) :
    n.state.validators.data = m.state.validators.data :=
  (processUpgrades_induction_within
    (property := fun z => .pectra ≤ z.fork ∧
      z.state.validators.data = m.state.validators.data)
    (fun {_ post} held stepOk before =>
      ⟨Nat.le_trans held.1 (Nat.le_of_lt post.property),
        (upgradeNext_validators_of_electra held.1 stepOk before).trans held.2⟩)
    ⟨electra, rfl⟩ computed (.inl early)).2

/-- A slot step sets no exit up to the bound, above the ejection floor. -/
private theorem moved_slot {bound : Epoch} {m n : ForkedBeaconState preset}
    (notFar : bound ≠ FAR_FUTURE_EPOCH) (electra : .pectra ≤ m.fork) (early : n.fork < .pq)
    (ok : advanceSlotAcross config checks m = .ok n) (floor : Floor config bound m) :
    Moved bound m.state.validators.data n.state.validators.data := by
  have flags := slashedFlagAt_advanceSlotAcross ok
  have fresh := (Step.slot ok).new_validators_unassigned early
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have kept := upgrades_validators (m := ⟨m.fork, advanced⟩) electra early upgraded
  have epoch : ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
      v.slashed = false → ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = false ∧
        (w.exitEpoch = v.exitEpoch ∨ bound < w.exitEpoch) := by
    rw [kept]
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
    have cachedValidators : run.cached.validators = m.state.validators := by rw [cachedEq]
    have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch m.state :=
      currentEpoch_congr (by rw [cachedEq])
    change ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
      v.slashed = false → ∃ w, run.epoched.validators.data[i]? = some w ∧ w.slashed = false ∧
        (w.exitEpoch = v.exitEpoch ∨ bound < w.exitEpoch)
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨boundary, epochOk⟩ | ⟨-, same⟩
    · have ends : (m.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        have := congrArg UInt64.toNat boundary
        rwa [UInt64.toNat_mod, run.next_toNat] at this
      rw [← cachedValidators]
      refine kept_epoch electra ?_ epochOk
      rw [cachedValidators, cachedEpoch]
      exact floor ends
    · rw [same, cachedValidators]
      exact fun i v found clean => ⟨v, found, clean, .inl rfl⟩
  refine ⟨fun i v found clean => ?_, fun i w found clean => ?_⟩
  · obtain ⟨w, foundW, cleanW, -⟩ := epoch i v found clean
    exact ⟨w, foundW, cleanW⟩
  · by_cases inside : i < m.state.validators.data.size
    · have foundV := Array.getElem?_eq_getElem inside
      generalize m.state.validators.data[i] = v at foundV
      have flag := flags i
      have cleanV : v.slashed = false := by
        simpa only [slashedFlagAt, found, foundV, Option.map_some, Option.getD_some, clean,
          eq_comm] using flag
      obtain ⟨u, foundU, -, exit⟩ := epoch i v foundV cleanV
      obtain rfl : u = w := Option.some.inj (foundU.symm.trans found)
      rcases exit with same | late
      · exact .inr ⟨v, foundV, cleanV, same⟩
      · exact .inl late
    · left
      rw [(fresh i w (Nat.le_of_not_lt inside) found).2]
      exact lt_far notFar

/-- An honest run sets no exit up to the bound, above the ejection floor at its slot steps. -/
private theorem moved_run {bound : Epoch} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {signing : XmssSigning}
    {first last : ForkedBeaconState preset}
    -- Run from `first` to `last`.
    (run : Run config checks first last)
    -- The bound is below `FAR_FUTURE_EPOCH`.
    (notFar : bound ≠ FAR_FUTURE_EPOCH)
    -- The run starts at or after Fulu.
    (fulu : .fusaka ≤ first.fork) :
    -- Under honesty, pre-PQ end fork, and the ejection floor, exits only move past `bound`.
    run.Honest config honest payloadVote key vrfSeed signing → last.fork < .pq →
    (∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
        Floor config bound before) →
    Moved bound first.state.validators.data last.state.validators.data := by
  induction run with
  | nil => exact fun _ _ _ => .refl _ _
  | @snoc middle last pre step ih =>
    intro honestRun early floor
    have middleFork : first.fork ≤ middle.fork := fork_le_of_chainSteps pre.chainSteps
    refine (ih (fun other member => honestRun other (.earlier member step))
      (Nat.lt_of_le_of_lt step.chainStep.fork_le early)
      (fun ok member => floor ok (.earlier member step))).trans ?_
    have good := honestRun step (.last pre step)
    cases step with
    | slot ok =>
      exact moved_slot notFar (Nat.le_trans (by decide) (Nat.le_trans fulu middleFork)) early ok
        (floor ok (.last pre _))
    | block engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have same := honestBlock_validators good.2.1 (Nat.le_trans fulu middleFork) early
        run.processedOk
      change Moved bound _ run.processed.validators.data
      rw [same]
      exact .refl _ _

/-! ### The condition along honest runs -/

private theorem active_iff {v : Validator} {epoch : Epoch} : isActiveValidator v epoch = true ↔
    v.activationEpoch ≤ epoch ∧ epoch < v.exitEpoch := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]

private theorem previous_le (state : BeaconState preset fork) :
    getPreviousEpoch state ≤ getCurrentEpoch state := by
  rw [UInt64.le_iff_toNat_le, getPreviousEpoch_toNat]
  omega

/-- After an honest run, the registry of its first state decides the condition. -/
private theorem noExit_iff {first last : ForkedBeaconState preset}
    -- Run from `first` to `last`.
    (run : Run config checks first last)
    -- End fork is before PQ and end epoch is below `FAR_FUTURE_EPOCH`.
    (early : last.fork < .pq) (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- Exits only moved past the last epoch along the run.
    (moved : Moved (getCurrentEpoch last.state) first.state.validators.data
      last.state.validators.data)
    -- Activation-before-exit order at `first`.
    (ordered : ActivationExitOrder first.state) :
    -- `NoExitAtBoundary` at `last` is decided by `first`'s registry.
    NoExitAtBoundary last.state ↔ ∀ v ∈ first.state.validators.data, v.slashed = false →
      isActiveValidator v (getPreviousEpoch last.state) = true →
        v.exitEpoch ≠ getCurrentEpoch last.state := by
  have life := run.registryLifecycle (.inl early)
  constructor
  · intro noExit v member clean active exits
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have found := Array.getElem?_eq_getElem inside
    generalize first.state.validators.data[i] = v at *
    obtain ⟨w, foundW, cleanW⟩ := moved.1 i v found clean
    obtain ⟨u, foundU, kept⟩ := life.validators i v found
    obtain rfl : u = w := Option.some.inj (foundU.symm.trans foundW)
    obtain ⟨started, running⟩ := active_iff.mp active
    have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far =>
      absurd (UInt64.lt_of_le_of_lt (UInt64.le_trans started (previous_le _)) (lt_far notFar))
        (by rw [far]; exact UInt64.lt_irrefl _)
    have exit := kept.exitEpoch (by rw [exits]; exact notFar)
    refine noExit u (Array.mem_of_getElem? foundW) cleanW (active_iff.mpr ⟨?_, ?_⟩)
      (exit.trans exits)
    · rw [kept.activationEpoch assigned]
      exact started
    · rw [exit]
      exact running
  · intro start w member clean active exits
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have found := Array.getElem?_eq_getElem inside
    generalize last.state.validators.data[i] = w at *
    rcases moved.2 i w found clean with late | ⟨v, foundV, cleanV, same⟩
    · rw [exits] at late
      exact UInt64.lt_irrefl _ late
    obtain ⟨u, foundU, kept⟩ := life.validators i v foundV
    obtain rfl : u = w := Option.some.inj (foundU.symm.trans found)
    obtain ⟨started, running⟩ := active_iff.mp active
    have order := ordered v (Array.mem_of_getElem? foundV)
    rw [← same, exits] at order
    have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far =>
      absurd (UInt64.lt_of_le_of_lt order (lt_far notFar))
        (by rw [far]; exact UInt64.lt_irrefl _)
    refine start v (Array.mem_of_getElem? foundV) cleanV (active_iff.mpr ⟨?_, ?_⟩)
      (same.symm.trans exits)
    · rw [← kept.activationEpoch assigned]
      exact started
    · rw [← same]
      exact running

/-- With no exit scheduled in the window, the condition holds at the last state. -/
private theorem noExit_of_unscheduled {first last : ForkedBeaconState preset} {bound : Epoch}
    (run : Run config checks first last) (within : getCurrentEpoch last.state ≤ bound)
    (moved : Moved (getCurrentEpoch last.state) first.state.validators.data
      last.state.validators.data)
    (unscheduled : ∀ v ∈ first.state.validators.data, v.slashed = false →
      getPreviousEpoch first.state < v.exitEpoch → bound < v.exitEpoch) :
    NoExitAtBoundary last.state := by
  by_cases genesis : (getCurrentEpoch last.state).toNat = 0
  · exact .of_genesis genesis
  intro w member clean active exits
  obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
  have found := Array.getElem?_eq_getElem inside
  generalize last.state.validators.data[i] = w at *
  rcases moved.2 i w found clean with late | ⟨v, foundV, cleanV, same⟩
  · rw [exits] at late
    exact UInt64.lt_irrefl _ late
  have later := currentEpoch_le_of_chainSteps run.chainSteps
  have started : getPreviousEpoch first.state < v.exitEpoch := by
    rw [← same, exits, UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat]
    rw [UInt64.le_iff_toNat_le] at later
    omega
  have late := unscheduled v (Array.mem_of_getElem? foundV) cleanV started
  rw [← same, exits] at late
  exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le late within)

/-! ### The upgrade to PQ -/

/-- In the epoch of the upgrade, activity is that before it, cut to the registered validators. -/
private theorem active_after_upgrade {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- Run starting right after `upgradeToPq`.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- Upgrade succeeded from `pre` to `after`.
    (computed : upgradeToPq config pre = .ok after)
    -- Queried epoch is at or before the upgrade epoch.
    {epoch : Epoch} (within : epoch ≤ getCurrentEpoch pre)
    -- Validator position in the registry.
    (position : Nat) :
    -- Activity matches pre-upgrade activity, restricted to PQ-registered at the upgrade epoch.
    isActiveAt last.state epoch position = (isActiveAt pre epoch position &&
      (decide (epoch < getCurrentEpoch pre) ||
        (getValidatorPqRegistrations pre).any (·.validatorIndex == position.toUInt64))) := by
  have same : getCurrentEpoch after = getCurrentEpoch pre := by
    unfold getCurrentEpoch
    rw [(upgradeFrame_upgradeToPq computed).slot]
  have kept := activeKept_of_chainSteps run.chainSteps (.inr (Nat.le_refl _)) epoch
    (UInt64.le_trans within (same ▸ getCurrentEpoch_le_activityFixedEpoch after)) position
  rw [kept, ← upgradeToPq_isActiveAt computed]

/-- With no exit at the boundary, activity in the previous epoch is activity in the current one. -/
private theorem noExit_iff_active {state : BeaconState preset fork} :
    NoExitAtBoundary state ↔ ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      v.slashed = false → isActiveAt state (getPreviousEpoch state) i = true →
        isActiveAt state (getCurrentEpoch state) i = true := by
  constructor
  · intro noExit i v found clean active
    simp only [isActiveAt, found] at active ⊢
    exact noExit.isActiveValidator_currentEpoch (Array.mem_of_getElem? found) clean active
  · intro stay v member clean active exits
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have found := Array.getElem?_eq_getElem inside
    generalize state.validators.data[i] = v at *
    have now := stay i v found clean (isActiveAt_eq_true_iff.mpr ⟨v, found, active⟩)
    simp only [isActiveAt, found] at now
    have := (active_iff.mp now).2
    rw [exits] at this
    exact UInt64.lt_irrefl _ this

/-- The unregistered signers make the bound fail when they outweigh the missing signers. -/
private theorem signers_exceed {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- Run starting after `upgradeToPq`.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- Upgrade succeeded from `pre` to `after`.
    (computed : upgradeToPq config pre = .ok after)
    -- Run stays in the upgrade epoch.
    (same : getCurrentEpoch last.state = getCurrentEpoch pre)
    {signers : List ValidatorIndex} {total signed left absent : Gwei}
    -- Total active balance at `last`.
    (totalOk : getTotalActiveBalance last.state = .ok total)
    -- Total balance of `signers`.
    (signedOk : getTotalBalance last.state signers = .ok signed)
    -- Total balance of unregistered signers.
    (leftOk : getTotalBalance last.state (signers.filter fun index =>
      !(getValidatorPqRegistrations pre).any (·.validatorIndex == index)) = .ok left)
    -- Total balance of absent current-epoch active validators.
    (absentOk : getTotalBalance last.state
      ((getActiveValidatorIndices last.state (getCurrentEpoch last.state)).filter fun index =>
        !signers.contains index) = .ok absent)
    -- Unregistered signers outweigh absent active validators.
    (more : absent < left) :
    -- Signers exceed total active balance.
    total < signed := by
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  obtain ⟨-, -, signedEq⟩ := getTotalBalance_ok_iff_stake.mp signedOk
  obtain ⟨-, -, leftEq⟩ := getTotalBalance_ok_iff_stake.mp leftOk
  obtain ⟨-, -, absentEq⟩ := getTotalBalance_ok_iff_stake.mp absentOk
  generalize activeEq : getActiveValidatorIndices last.state (getCurrentEpoch last.state) = active
    at *
  have split := Models.stake_add_stake_sdiff
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat)
    signers.toFinset active.toFinset
  -- The active validators that did not sign are the active ones outside the signers.
  have missing : (active.filter fun index => !signers.contains index).toFinset =
      active.toFinset \ signers.toFinset := by
    ext index
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sdiff, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not]
  -- An unregistered signer is not active in the epoch of the upgrade.
  have gone : (signers.filter fun index =>
      !(getValidatorPqRegistrations pre).any (·.validatorIndex == index)).toFinset ⊆
      signers.toFinset \ active.toFinset := by
    intro index member
    rw [List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at member
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
    refine ⟨member.1, fun isActive => ?_⟩
    rw [← activeEq, mem_getActiveValidatorIndices_iff_isActiveAt] at isActive
    obtain ⟨position, now, rfl⟩ := isActive
    rw [active_after_upgrade run computed (by rw [same]; exact UInt64.le_refl _), member.2,
      Bool.or_false, same, Bool.and_eq_true, decide_eq_true_eq] at now
    exact UInt64.lt_irrefl _ now.2
  rw [missing] at absentEq
  have lower := Models.stake_mono
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat) gone
  have part := Models.stake_mono
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat)
    (Finset.sdiff_subset (s := signers.toFinset) (t := active.toFinset))
  rw [UInt64.lt_iff_toNat_lt] at more ⊢
  omega

/-! ### Ejections -/

/-- The slot step that ends an epoch ejects a validator at or below the ejection balance.

With a positive withdrawability delay, the exit epoch is set. -/
private theorem ejected_slot {m n : ForkedBeaconState preset}
    -- Fork bounds from Electra to before PQ.
    (electra : .pectra ≤ m.fork) (early : n.fork < .pq)
    -- Slot step ending an epoch.
    (ok : advanceSlotAcross config checks m = .ok n)
    -- The slot ends an epoch.
    (ends : (m.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Active unslashed validator at `i` with no exit set and balance at or below ejection.
    {i : Nat} {v : Validator}
    -- Validator lookup at `i`.
    (found : m.state.validators.data[i]? = some v)
    -- Exit epoch is unset.
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    -- Activation eligibility epoch is set.
    (eligible : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)
    -- Validator is active in the current epoch.
    (active : isActiveValidator v (getCurrentEpoch m.state) = true)
    -- Effective balance is at or below ejection balance.
    (low : v.effectiveBalance ≤ config.EJECTION_BALANCE) :
    -- The updated record receives a future exit epoch.
    ∃ w, n.state.validators.data[i]? = some w ∧
      (getCurrentEpoch m.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → w.exitEpoch ≠ FAR_FUTURE_EPOCH) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [upgrades_validators (m := ⟨m.fork, advanced⟩) electra early upgraded]
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedValidators : run.cached.validators = m.state.validators := by rw [cachedEq]
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch m.state :=
    currentEpoch_congr (by rw [cachedEq])
  change ∃ w, run.epoched.validators.data[i]? = some w ∧ _
  have boundary : run.next % preset.SLOTS_PER_EPOCH = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, run.next_toNat]
    exact ends
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨inside, -⟩
  swap
  · exact absurd boundary inside
  obtain ⟨ready, registered, before, updated, rest⟩ := processEpoch_registryCut epochOk
  obtain ⟨validators, slot⟩ := head_eq before
  have epoch := (currentEpoch_congr slot).trans cachedEpoch
  obtain ⟨A, activation, outcomes⟩ := processRegistryUpdates_cases_of_electra electra updated
  rw [epoch] at activation
  obtain ⟨bounded, activation⟩ := computeActivationExitEpoch_ok_iff.mp activation
  obtain ⟨w, foundW, outcome⟩ :=
    outcomes i v (by rw [validators, cachedValidators]; exact found)
  have late : A ≤ w.exitEpoch ∧
      (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → w.exitEpoch ≠ FAR_FUTURE_EPOCH) := by
    unfold ElectraRegistry.Outcome at outcome
    rw [epoch] at outcome
    rcases outcome with ⟨queued, _⟩ | ⟨_, _, _, started, _⟩ |
      ⟨_, _, _, _, x, y, rfl, fits, late⟩ | ⟨_, high, _⟩ | ⟨_, high, _⟩
    · simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queued
      exact absurd queued.1 eligible
    · exact absurd unset started
    · refine ⟨late, fun positive far => ?_⟩
      have small := (addChecked_ok_iff.mp fits).1
      have value : x.toNat = 2 ^ 64 - 1 := congrArg UInt64.toNat far
      omega
    · exact absurd ⟨active, low⟩ high
    · exact absurd ⟨active, low⟩ high
  obtain ⟨u, foundU, -, exitU⟩ :=
    kept_trace (bound := FAR_FUTURE_EPOCH) rest (by decide) i w foundW
  have same : u.exitEpoch = w.exitEpoch := by
    rcases exitU with same | after
    · exact same
    · rw [UInt64.lt_iff_toNat_lt] at after
      have := u.exitEpoch.toNat_lt
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
  refine ⟨u, foundU, ?_, ?_⟩
  · have first := late.1
    rw [UInt64.le_iff_toNat_le, activation] at first
    rw [same]
    omega
  · rw [same]
    exact late.2

/-! ### Public characterizations along runs -/

/-- In the PQ upgrade epoch, pre-upgrade activity and PQ registrations decide `NoExitAtBoundary`. -/
theorem noExitAtBoundary_iff_of_upgradeToPq
    -- Run starting right after `upgradeToPq`.
    {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}
    {last : ForkedBeaconState preset} (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeded from `pre` to `after`.
    (computed : upgradeToPq config pre = .ok after)
    -- The run stays in the upgrade epoch.
    (same : getCurrentEpoch last.state = getCurrentEpoch pre)
    -- The upgrade epoch is past genesis.
    (late : 0 < (getCurrentEpoch pre).toNat) :
    -- `NoExitAtBoundary` holds iff prior-epoch active validators stayed active and registered.
    NoExitAtBoundary last.state ↔
      ∀ (position : Nat) (validator : Validator),
        last.state.validators.data[position]? = some validator → validator.slashed = false →
        isActiveAt pre (getPreviousEpoch pre) position = true →
          isActiveAt pre (getCurrentEpoch pre) position = true ∧
            ∃ registration ∈ getValidatorPqRegistrations pre,
              registration.validatorIndex = position.toUInt64 := by
  have previous : getPreviousEpoch last.state = getPreviousEpoch pre := by
    rw [← UInt64.toNat_inj, getPreviousEpoch_toNat, getPreviousEpoch_toNat, same]
  have before : getPreviousEpoch pre < getCurrentEpoch pre := by
    rw [UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat]
    omega
  rw [noExit_iff_active, previous, same]
  refine forall_congr' fun position => forall_congr' fun validator =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [active_after_upgrade run computed (UInt64.le_of_lt before),
    active_after_upgrade run computed (UInt64.le_refl _), decide_eq_true before,
    decide_eq_false (UInt64.lt_irrefl _), Bool.true_or, Bool.and_true, Bool.false_or,
    Bool.and_eq_true, Array.any_eq_true']
  simp only [beq_iff_eq]

/-- In the PQ upgrade epoch, `SignersWithinActive` fails if unregistered signers outweigh rest. -/
theorem not_signersWithinActive_of_upgradeToPq
    -- Run starting right after `upgradeToPq`.
    {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}
    {last : ForkedBeaconState preset} (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeded from `pre` to `after`.
    (computed : upgradeToPq config pre = .ok after)
    -- The run stays in the upgrade epoch.
    (same : getCurrentEpoch last.state = getCurrentEpoch pre)
    -- Fork and participation flag at `last`.
    (altair : .altair ≤ last.fork) (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length)
    -- Signers, active/signer/unregistered/absent balances, and cached state.
    {signers : List ValidatorIndex} {total signed left absent : Gwei}
    {cached : BeaconState preset last.fork}
    -- Previous-epoch unslashed signers for `flag`.
    (signersOk : getUnslashedParticipatingIndices last.state altair flag.val.toUInt64
      (getPreviousEpoch last.state) = .ok signers)
    -- Total active balance at `last`.
    (totalOk : getTotalActiveBalance last.state = .ok total)
    -- Total balance of `signers`.
    (signedOk : getTotalBalance last.state signers = .ok signed)
    -- Total balance of signers without a PQ registration.
    (leftOk : getTotalBalance last.state (signers.filter fun index =>
      !(getValidatorPqRegistrations pre).any (·.validatorIndex == index)) = .ok left)
    -- Total balance of current-epoch active validators absent from `signers`.
    (absentOk : getTotalBalance last.state
      ((getActiveValidatorIndices last.state (getCurrentEpoch last.state)).filter fun index =>
        !signers.contains index) = .ok absent)
    -- Unregistered signers outweigh absent active validators.
    (more : absent < left)
    -- State after `processSlot`.
    (cachedOk : processSlot last.state = .ok cached) :
    -- `SignersWithinActive` fails at `cached`.
    ¬ SignersWithinActive config cached := by
  intro within
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  have bounded := (within total totalOk).2 altair flag signers signed signersOk signedOk
  exact UInt64.not_le.mpr
    (signers_exceed run computed same totalOk signedOk leftOk absentOk more) bounded

/-- On an honest Fulu-to-Heze run without early ejections, `first` decides `NoExitAtBoundary`. -/
theorem noExitAtBoundary_iff_of_honest_run
    -- Honest run from `first` to `last`.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {signing : XmssSigning} {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    -- Every block in the run is honest.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The run starts at or after Fulu and ends before PQ.
    (fulu : .fusaka ≤ first.fork) (early : last.fork < .pq)
    -- The last epoch is not `FAR_FUTURE_EPOCH`.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- No active unslashed validator is below `EJECTION_BALANCE` at an epoch end before lookahead.
    (floor : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (getCurrentEpoch before.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        (getCurrentEpoch last.state).toNat →
      ∀ validator ∈ before.state.validators.data, validator.slashed = false →
        validator.exitEpoch = FAR_FUTURE_EPOCH →
        isActiveValidator validator (getCurrentEpoch before.state) = true →
          config.EJECTION_BALANCE < validator.effectiveBalance)
    -- Activation-before-exit order at the first state.
    (ordered : ActivationExitOrder first.state) :
    -- `NoExitAtBoundary` at `last` depends only on the first state's registry.
    NoExitAtBoundary last.state ↔
      ∀ validator ∈ first.state.validators.data, validator.slashed = false →
        isActiveValidator validator (getPreviousEpoch last.state) = true →
          validator.exitEpoch ≠ getCurrentEpoch last.state :=
  noExit_iff run early notFar
    (moved_run run notFar fulu honestRun early fun ok member ends soon =>
      floor ok member ends soon) ordered

/-- Honest Fulu-to-Heze runs without early ejections or scheduled exits meet `SignersAtEnds`. -/
theorem signersAtEnds_of_honest_run_unscheduled
    -- Honest run from `first` to `last`.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {signing : XmssSigning} {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    -- Every block in the run is honest.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The run starts at or after Fulu and ends before PQ.
    (fulu : .fusaka ≤ first.fork) (early : last.fork < .pq)
    -- The last epoch is not `FAR_FUTURE_EPOCH`.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- No active unslashed validator is below `EJECTION_BALANCE` at an epoch end before lookahead.
    (floor : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (getCurrentEpoch before.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        (getCurrentEpoch last.state).toNat →
      ∀ validator ∈ before.state.validators.data, validator.slashed = false →
        validator.exitEpoch = FAR_FUTURE_EPOCH →
        isActiveValidator validator (getCurrentEpoch before.state) = true →
          config.EJECTION_BALANCE < validator.effectiveBalance)
    -- No unslashed validator in `first` is scheduled to exit during the run's epochs.
    (unscheduled : ∀ validator ∈ first.state.validators.data, validator.slashed = false →
      getPreviousEpoch first.state < validator.exitEpoch →
        getCurrentEpoch last.state < validator.exitEpoch) :
    -- `SignersAtEnds` holds along the run.
    run.SignersAtEnds := by
  refine run.signersAtEnds_of_noExitAtBoundary
    (fun old => absurd old (Nat.not_lt_of_le (Nat.le_trans (by decide) fulu)))
    (.of_altair (Nat.le_trans (by decide) fulu) _) ?_
  intro before after ok member _
  obtain ⟨start, tail, rfl⟩ := run.contains_split _ member
  have ahead : getCurrentEpoch before.state ≤ getCurrentEpoch last.state :=
    UInt64.le_trans (Step.slot ok).chainStep.currentEpoch_le
      (currentEpoch_le_of_chainSteps tail.chainSteps)
  have inside {x y : ForkedBeaconState preset} {step : Step config checks x y}
      (member : start.Contains step) :
      ((start.snoc (.slot ok)).append tail).Contains step :=
    (Run.contains_append _ _ _).mpr (.inl (.earlier member _))
  refine noExit_of_unscheduled start ahead (moved_run start (fun far => ?_) fulu
    (fun step member => honestRun step (inside member))
    (Nat.lt_of_le_of_lt (Run.fork_le_last_of_contains _ member) early)
    (fun ok member ends soon => floor ok (inside member) ends
      (Nat.lt_of_lt_of_le soon (UInt64.le_iff_toNat_le.mp ahead)))) unscheduled
  rw [far] at ahead
  exact UInt64.lt_irrefl _ (UInt64.lt_of_le_of_lt ahead (lt_far notFar))

/-- Honest Fulu-to-Heze runs without early ejections or exits meet `SignersWithinActive`. -/
theorem signersWithinActive_of_honest_run_unscheduled
    -- Honest run from `first` to `last`.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {signing : XmssSigning} {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    -- Every block in the run is honest.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The run starts at or after Fulu and ends before PQ.
    (fulu : .fusaka ≤ first.fork) (early : last.fork < .pq)
    -- The last epoch is not `FAR_FUTURE_EPOCH`.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- No active unslashed validator is below `EJECTION_BALANCE` at an epoch end before lookahead.
    (floor : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (getCurrentEpoch before.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        (getCurrentEpoch last.state).toNat →
      ∀ validator ∈ before.state.validators.data, validator.slashed = false →
        validator.exitEpoch = FAR_FUTURE_EPOCH →
        isActiveValidator validator (getCurrentEpoch before.state) = true →
          config.EJECTION_BALANCE < validator.effectiveBalance)
    -- No unslashed validator in `first` is scheduled to exit during the run's epochs.
    (unscheduled : ∀ validator ∈ first.state.validators.data, validator.slashed = false →
      getPreviousEpoch first.state < validator.exitEpoch →
        getCurrentEpoch last.state < validator.exitEpoch)
    -- State after `processSlot` at `last`.
    {cached : BeaconState preset last.fork} (cachedOk : processSlot last.state = .ok cached) :
    -- `SignersWithinActive` holds at `cached`.
    SignersWithinActive config cached :=
  NoExitAtBoundary.signersWithinActive_of_processSlot
    (noExit_of_unscheduled run (UInt64.le_refl _)
      (moved_run run notFar fulu honestRun early fun ok member ends soon =>
        floor ok member ends soon) unscheduled)
    (.of_altair (Nat.le_trans (by decide)
      (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))) _) cachedOk

/-- An epoch-end ejection breaks `NoExitAtBoundary` once an honest run reaches its exit epoch. -/
theorem exists_ejected_not_noExitAtBoundary
    -- Honest run following an epoch-end slot step.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {signing : XmssSigning} {before after last : ForkedBeaconState preset}
    -- The epoch-end slot step from `before` to `after` and subsequent run to `last`.
    (ok : advanceSlotAcross config checks before = .ok after) (run : Run config checks after last)
    -- Every block in the run is honest.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- Fork bounds from Fulu to before PQ.
    (fulu : .fusaka ≤ before.fork) (early : last.fork < .pq)
    -- The last epoch is not `FAR_FUTURE_EPOCH`.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- The slot step ends an epoch.
    (ends : (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Target validator position and record.
    {position : Nat} {validator : Validator}
    -- Validator lookup at `position`.
    (found : before.state.validators.data[position]? = some validator)
    -- Validator is unslashed.
    (clean : validator.slashed = false)
    -- Exit epoch is unset.
    (unset : validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- Activation eligibility epoch is set.
    (eligible : validator.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)
    -- Validator is active at the current epoch.
    (active : isActiveValidator validator (getCurrentEpoch before.state) = true)
    -- Effective balance is at or below `EJECTION_BALANCE`.
    (low : validator.effectiveBalance ≤ config.EJECTION_BALANCE) :
    -- The ejected record gets a future exit epoch where `NoExitAtBoundary` fails if reached.
    ∃ ejected, after.state.validators.data[position]? = some ejected ∧
      (getCurrentEpoch before.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        ejected.exitEpoch.toNat ∧
      (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
        ejected.exitEpoch ≠ FAR_FUTURE_EPOCH) ∧
      (getCurrentEpoch last.state = ejected.exitEpoch → ¬ NoExitAtBoundary last.state) := by
  have forward : before.fork ≤ after.fork := (Step.slot ok).chainStep.fork_le
  have earlyAfter : after.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) early
  have electra : Fork.pectra ≤ before.fork := Nat.le_trans (by decide) fulu
  obtain ⟨ejected, foundAfter, late, assignedExit⟩ :=
    ejected_slot electra earlyAfter ok ends found unset eligible active low
  refine ⟨ejected, foundAfter, late, assignedExit, fun reached noExit => ?_⟩
  have zero : (0 : Epoch) ≠ FAR_FUTURE_EPOCH := by decide
  have cleanAfter : ejected.slashed = false := by
    obtain ⟨w, foundW, cleanW⟩ := (moved_slot (bound := 0) zero electra earlyAfter ok
      (fun _ soon => absurd soon (Nat.not_lt_zero _))).1 position validator found clean
    rwa [Option.some.inj (foundW.symm.trans foundAfter)] at cleanW
  obtain ⟨w, foundW, cleanW⟩ := (moved_run (bound := 0) run zero (Nat.le_trans fulu forward)
    honestRun early (fun _ _ _ soon => absurd soon (Nat.not_lt_zero _))).1 position ejected
      foundAfter cleanAfter
  obtain ⟨u, foundU, step⟩ :=
    ((Run.nil.snoc (Step.slot ok)).registryLifecycle (.inl earlyAfter)).validators
      position validator found
  obtain rfl : u = ejected := Option.some.inj (foundU.symm.trans foundAfter)
  obtain ⟨z, foundZ, rest⟩ := (run.registryLifecycle (.inl early)).validators position u foundU
  obtain rfl : z = w := Option.some.inj (foundZ.symm.trans foundW)
  obtain ⟨started, running⟩ := active_iff.mp active
  rw [unset] at running
  have assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far =>
    absurd (UInt64.lt_of_le_of_lt started running) (by rw [far]; exact UInt64.lt_irrefl _)
  have startAfter := step.activationEpoch assigned
  have startLast := rest.activationEpoch (by rw [startAfter]; exact assigned)
  have exit := (rest.exitEpoch (by rw [← reached]; exact notFar)).trans reached.symm
  refine noExit z (Array.mem_of_getElem? foundW) cleanW (active_iff.mpr ⟨?_, ?_⟩) exit
  · rw [startLast, startAfter, UInt64.le_iff_toNat_le, getPreviousEpoch_toNat, reached]
    rw [UInt64.le_iff_toNat_le] at started
    omega
  · rw [exit, UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat, reached]
    omega

end EthLib.Consensus
