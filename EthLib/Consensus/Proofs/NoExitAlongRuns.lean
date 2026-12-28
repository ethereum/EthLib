module

public import EthLib.Consensus.Proofs.HonestRunSlotSteps
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import EthLib.Consensus.Proofs.Transition.RegistryOutcomes
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.Totality.SignersBeforeAltair

/-!
# Proofs: no exit at an epoch boundary along honest runs from Fulu to PQ

On an honest run from Fulu, the first registry decides if a validator exits at the last boundary.

That holds when the run can reach the exit of no ejection.

With no exit scheduled within the run, or at its last epoch, the signers fit the active balance.

An epoch-end ejection makes a validator exit at a boundary once an honest run reaches its exit.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64 EthLib.Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Base.Fork}

/-! ## Honest blocks keep the registry -/

/-- An empty list of operations keeps the state. -/
private theorem foldlM_nil_ok {α : Type} {f : BeaconState preset fork → α → Except TransitionError
      (BeaconState preset fork)} {items : Array α} {s t : BeaconState preset fork}
    (none : items = #[]) (ok : items.toList.foldlM f s = .ok t) : t = s := by
  subst none
  exact (Except.ok.inj ok).symm

/-- The operations of an honest block from Fulu and before PQ keep the validators. -/
private theorem operations_validators {state input after : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    {parentSlot : Slot} (honest : HonestBlock config state key vrfSeed block)
    (fulu : .fusaka ≤ fork) (before : fork < .pq)
    (computed : processOperations config checks input block.body parentSlot = .ok after) :
    after.validators = input.validators := by
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) fulu
  have attested {items : List (Attestation preset fork)} {s t : BeaconState preset fork}
      (ok : items.foldlM (processAttestation config checks · parentSlot ·) s = .ok t) :
      t.validators = s.validators :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => b.validators = a.validators)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => (processAttestation_registry ok).1) ok
  have noChanges : block.body.credentialChanges = #[] := by
    rw [BeaconBlockBody.credentialChanges, dite_eq_left ⟨capella, before⟩]
    exact honest.changes ⟨capella, before⟩
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨run, rfl⟩ := processOperations_steps_of_gloas gloas computed
    rw [run.result_eq_changed,
      foldlM_nil_ok noChanges run.changedOk,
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
    simp only [processBlsToExecutionChanges, noChanges, Array.foldlM_empty, pure, Except.pure,
      Except.ok.injEq] at changesOk
    subst requestsOk changesOk
    rw [foldlM_nil_ok honest.voluntaryExits exitsOk,
      foldlM_nil_ok (honest.deposits_eq_empty_of_fusaka fulu
        (Nat.lt_of_lt_of_le (Nat.lt_of_not_le gloas) (by decide))) depositsOk, attested attestedOk,
      foldlM_nil_ok honest.attesterSlashings attestersOk,
      foldlM_nil_ok honest.proposerSlashings proposersOk]

/-- From Gloas to Heze, a parent payload with no execution request keeps the validators. -/
private theorem parent_validators {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} (gloas : .glamsterdam ≤ fork) (before : fork < .pq)
    (noRequest : (body.parentExecutionRequests gloas).isEmpty gloas = true)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    after.validators = state.validators := by
  rcases processParentExecutionPayload_ok computed with ⟨_, _, rfl⟩ | ⟨_, settled, _, _, _, _, _,
    _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, _,
    exitRequestsOk, _, rfl⟩
  · rfl
  obtain ⟨deposits, withdrawals, consolidations, builders, exits, -, -⟩ :=
    ExecutionRequests.isEmpty_iff.mp noRequest
  rw [processParentVoluntaryExits_of_lt_pq before] at exitRequestsOk
  obtain rfl := Except.ok.inj exitRequestsOk
  rw [foldlM_nil_ok exits exitsOk, foldlM_nil_ok builders buildersOk,
    foldlM_nil_ok consolidations consolidationsOk, foldlM_nil_ok withdrawals withdrawalsOk,
    foldlM_nil_ok deposits depositsOk]
  change settled.validators = state.validators
  rw [settleParentPayment_eq settledOk]

/-- An honest block from Fulu and before PQ keeps the validators. -/
private theorem honestBlock_validators {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {key : Signatures.SecretKey} {vrfSeed : Bytes32}
    {block : BeaconBlock preset fork} (honest : HonestBlock config state key vrfSeed block)
    (fulu : .fusaka ≤ fork) (before : fork < .pq)
    (computed : processBlock config checks engine state block = .ok after) :
    after.validators = state.validators := by
  obtain ⟨_, _, _, _, _, first, middle, final⟩ := processBlock_parts_of
    (fun a b => b.validators = a.validators) (fun a b => b.validators = a.validators)
    (fun a b => b.validators = a.validators)
    (fun started => started.step_of (fun a b => b.validators = a.validators) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun gloas ok =>
        parent_validators gloas before (honest.noParentRequestsBeforePq gloas before) ok)
      (fun ok => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; rfl)
      (fun _ ok => processBlockExecution_validators ok)
      (fun ok => by obtain ⟨_, rfl⟩ := processRandao_eq ok; rfl)
      (fun _ ok => by obtain ⟨-, -, rest⟩ := processEth1Data_eq ok; rw [← rest]))
    (fun ok => operations_validators honest fulu before ok)
    (fun _ => rfl)
    (fun ok => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; rfl)
    computed
  exact final.trans (middle.trans first)

/-! ## Epoch transitions -/

/-- Each validator keeps its slashed flag and its exit epoch. -/
private def Kept (old new : Array Validator) : Prop :=
  ∀ (i : Nat) (v : Validator), old[i]? = some v →
    ∃ w, new[i]? = some w ∧ w.slashed = v.slashed ∧ w.exitEpoch = v.exitEpoch

private theorem Kept.of_eq {old new : Array Validator} (same : new = old) : Kept old new :=
  fun _ v found => ⟨v, same ▸ found, rfl, rfl⟩

private theorem Kept.trans {one two three : Array Validator} (first : Kept one two)
    (second : Kept two three) : Kept one three := by
  intro i v found
  obtain ⟨w, foundW, slashedW, exitW⟩ := first i v found
  obtain ⟨u, foundU, slashedU, exitU⟩ := second i w foundW
  exact ⟨u, foundU, slashedU.trans slashedW, exitU.trans exitW⟩

/-- The stages of an epoch other than the registry updates keep exit epochs. -/
private theorem kept_trace {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    EpochStage.registry ∉ stages → Kept s.validators.data t.validators.data := by
  induction trace with
  | nil => exact fun _ => .of_eq rfl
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
          exact fun i v found => ⟨v, processPendingDeposits_getElem? edge i v found, rfl, rfl⟩
        · rw [dite_eq_right electra] at edge
          exact .of_eq (by rw [edge])
      case effectiveBalances =>
        intro i v found
        obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned edge found
        obtain ⟨effectiveBalance, updated, -⟩ :=
          processEffectiveBalanceUpdates_effectiveBalance_eq edge found owned
        exact ⟨{ v with effectiveBalance }, updated, rfl, rfl⟩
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

/-- Above the ejection floor, an epoch keeps each unslashed exit or sets it past the bound. -/
private theorem kept_epoch {bound : Epoch} {s t : BeaconState preset fork}
    -- The fork is at least Electra.
    (electra : .pectra ≤ fork)
    -- If epoch + lookahead < bound, each active, unslashed, unexited validator exceeds ejection.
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
  obtain ⟨_, _, before, updated, rest⟩ := processEpoch_registryCut computed
  obtain ⟨validators, slot⟩ := head_eq before
  obtain ⟨_, activation, outcomes⟩ := processRegistryUpdates_cases_of_electra electra updated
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
  obtain ⟨u, foundU, slashedU, exitU⟩ := kept_trace rest (by decide) i w foundW
  exact ⟨u, foundU, slashedU.trans middle.1, by rw [exitU]; exact middle.2⟩

/-! ## Slot steps and honest runs -/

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
    epoch < FAR_FUTURE_EPOCH :=
  UInt64.lt_of_le_of_ne (le_farFuture _) notFar

/-- A slot step sets no exit up to the bound, above the ejection floor. -/
private theorem moved_slot {bound : Epoch} {m n : ForkedBeaconState preset}
    (notFar : bound ≠ FAR_FUTURE_EPOCH) (electra : .pectra ≤ m.fork) (early : n.fork < .pq)
    (ok : advanceSlotAcross config checks m = .ok n) (floor : Floor config bound m) :
    Moved bound m.state.validators.data n.state.validators.data := by
  have flags := slashedFlagAt_advanceSlotAcross ok
  have fresh := (Step.slot ok).new_validators_unassigned early
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have kept :=
    DirectSafety.processUpgrades_validators_of_electra (s := ⟨m.fork, advanced⟩) electra
      (.of_lt_pq early) upgraded
  have epoch : ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
      v.slashed = false → ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = false ∧
        (w.exitEpoch = v.exitEpoch ∨ bound < w.exitEpoch) := by
    rw [kept]
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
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
    -- Before PQ, under honesty and the ejection floor, exits only move past `bound`.
    last.fork < .pq → run.Honest config honest payloadVote key vrfSeed signing →
    (∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
        Floor config bound before) →
    Moved bound first.state.validators.data last.state.validators.data := by
  induction run with
  | nil => exact fun _ _ _ => .refl _ _
  | @snoc middle last pre step ih =>
    intro before honestRun floor
    have middleFork : first.fork ≤ middle.fork := fork_le_of_chainSteps pre.chainSteps
    have middleEarly : middle.fork < .pq := Nat.lt_of_le_of_lt step.chainStep.fork_le before
    refine (ih middleEarly (fun other member => honestRun other (.earlier member step))
      (fun ok member => floor ok (.earlier member step))).trans ?_
    have good := honestRun step (.last pre step)
    cases step with
    | slot ok =>
      exact moved_slot notFar (Nat.le_trans (by decide) (Nat.le_trans fulu middleFork)) before ok
        (floor ok (.last pre _))
    | block engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have same := honestBlock_validators good.2.1 (Nat.le_trans fulu middleFork) middleEarly
        run.processedOk
      change Moved bound _ run.processed.validators.data
      rw [same]
      exact .refl _ _

/-! ## The condition along honest runs -/

private theorem active_iff {v : Validator} {epoch : Epoch} : isActiveValidator v epoch = true ↔
    v.activationEpoch ≤ epoch ∧ epoch < v.exitEpoch := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]

/-- After an honest run, the registry of its first state decides the condition. -/
private theorem noExit_iff {first last : ForkedBeaconState preset}
    -- Run from `first` to `last`.
    (run : Run config checks first last)
    -- The run ends before PQ.
    (early : last.fork < .pq)
    -- End epoch is below `FAR_FUTURE_EPOCH`.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- Exits only moved past the last epoch along the run.
    (moved : Moved (getCurrentEpoch last.state) first.state.validators.data
      last.state.validators.data)
    -- Activation-before-exit order at `first`.
    (ordered : ActivationExitOrder first.state) :
    -- `NoExitAtBoundary` at `last` is decided by `first`'s registry.
    NoExitAtBoundary last.state ↔ ∀ v ∈ first.state.validators.data, v.slashed = false →
      isActiveValidator v (getPreviousEpoch last.state) = true →
        v.exitEpoch ≠ getCurrentEpoch last.state := by
  have life := run.registryLifecycle (.of_lt_pq early)
  constructor
  · intro noExit v member clean active exits
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have found := Array.getElem?_eq_getElem inside
    generalize first.state.validators.data[i] = v at *
    obtain ⟨w, foundW, cleanW⟩ := moved.1 i v found clean
    obtain ⟨u, foundU, kept⟩ := life.validators i v found
    obtain rfl : u = w := Option.some.inj (foundU.symm.trans foundW)
    obtain ⟨started, running⟩ := active_iff.mp active
    have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := Internal.assigned_of_active active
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

/-- With no exit scheduled up to the bound, no validator exits at the last boundary. -/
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

/-- With no unslashed exit of the first registry at the last epoch, no validator exits there. -/
private theorem noExit_of_unexited {first last : ForkedBeaconState preset}
    (moved : Moved (getCurrentEpoch last.state) first.state.validators.data
      last.state.validators.data)
    (unexited : ∀ v ∈ first.state.validators.data, v.slashed = false →
      v.exitEpoch ≠ getCurrentEpoch last.state) :
    NoExitAtBoundary last.state := by
  intro w member clean _ exits
  obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
  have found := Array.getElem?_eq_getElem inside
  generalize last.state.validators.data[i] = w at *
  rcases moved.2 i w found clean with late | ⟨v, foundV, cleanV, same⟩
  · rw [exits] at late
    exact UInt64.lt_irrefl _ late
  exact unexited v (Array.mem_of_getElem? foundV) cleanV (same.symm.trans exits)

/-! ## Ejections -/

/-- The slot step that ends an epoch ejects a validator at or below the ejection balance.

With a positive withdrawability delay, the exit epoch is set. -/
private theorem ejected_slot {m n : ForkedBeaconState preset}
    -- Fork is at least Electra.
    (electra : .pectra ≤ m.fork)
    -- The slot step ends before PQ.
    (early : n.fork < .pq)
    -- Slot step from `m` to `n`.
    (ok : advanceSlotAcross config checks m = .ok n)
    -- The slot ends an epoch.
    (ends : (m.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Target validator lookup at `i`.
    {i : Nat} {v : Validator} (found : m.state.validators.data[i]? = some v)
    -- Exit epoch is unset.
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    -- Activation eligibility epoch is set.
    (eligible : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)
    -- Validator is active in the current epoch.
    (active : isActiveValidator v (getCurrentEpoch m.state) = true)
    -- Effective balance is at or below ejection balance.
    (low : v.effectiveBalance ≤ config.EJECTION_BALANCE) :
    -- The updated record is at `i` in `n`.
    ∃ w, n.state.validators.data[i]? = some w ∧
      -- Its exit epoch lies past the lookahead window.
      (getCurrentEpoch m.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      -- With positive withdrawability delay, its exit epoch is finite.
      (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → w.exitEpoch ≠ FAR_FUTURE_EPOCH) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [DirectSafety.processUpgrades_validators_of_electra (s := ⟨m.fork, advanced⟩) electra
    (.of_lt_pq early) upgraded]
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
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
  obtain ⟨_, _, before, updated, rest⟩ := processEpoch_registryCut epochOk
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
  obtain ⟨u, foundU, -, same⟩ := kept_trace rest (by decide) i w foundW
  refine ⟨u, foundU, ?_, ?_⟩
  · have first := late.1
    rw [UInt64.le_iff_toNat_le, activation] at first
    rw [same]
    omega
  · rw [same]
    exact late.2

/-! ## Public characterizations along honest runs -/

/-- On an honest run from Fulu that reaches no ejection, the first registry decides the exits. -/
theorem Run.Honest.noExitAtBoundary_iff
    -- Honest run from `first` to `last`.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {signing : XmssSigning} {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    -- The run ends before PQ.
    (early : last.fork < .pq)
    -- Every block in the run is honest.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The run starts at or after Fulu.
    (fulu : .fusaka ≤ first.fork)
    -- The last epoch is not `FAR_FUTURE_EPOCH`.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- At epoch ends with epoch + lookahead < last, active unslashed unexited ones exceed ejection.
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
    -- `NoExitAtBoundary` at `last` holds iff `first`'s registry schedules no boundary exit.
    NoExitAtBoundary last.state ↔
      ∀ validator ∈ first.state.validators.data, validator.slashed = false →
        isActiveValidator validator (getPreviousEpoch last.state) = true →
          validator.exitEpoch ≠ getCurrentEpoch last.state :=
  noExit_iff run early notFar
    (moved_run run notFar fulu early honestRun fun ok member ends soon =>
      floor ok member ends soon) ordered

/-- On honest runs from Fulu with no reached ejection or scheduled exit, signers fit each epoch. -/
theorem Run.Honest.signersAtEnds_of_unscheduled
    -- Honest run from `first` to `last`.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {signing : XmssSigning} {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    -- The run ends before PQ.
    (early : last.fork < .pq)
    -- Every block in the run is honest.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The run starts at or after Fulu.
    (fulu : .fusaka ≤ first.fork)
    -- The last epoch is not `FAR_FUTURE_EPOCH`.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- At epoch ends with epoch + lookahead < last, active unslashed unexited ones exceed ejection.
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
    (Nat.lt_of_le_of_lt (Nat.le_trans (Step.slot ok).chainStep.fork_le
      (fork_le_of_chainSteps tail.chainSteps)) early)
    (fun step member => honestRun step (inside member))
    (fun ok member ends soon => floor ok (inside member) ends
      (Nat.lt_of_lt_of_le soon (UInt64.le_iff_toNat_le.mp ahead)))) unscheduled
  rw [far] at ahead
  exact UInt64.lt_irrefl _ (UInt64.lt_of_le_of_lt ahead (lt_far notFar))

/-- After an honest run from Fulu with no exit at its last epoch, the cached slot fits signers. -/
theorem Run.Honest.signersWithinActive_of_unexited
    -- Honest run from `first` to `last`.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {signing : XmssSigning} {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    -- The run ends before PQ.
    (early : last.fork < .pq)
    -- Every block in the run is honest.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The run starts at or after Fulu.
    (fulu : .fusaka ≤ first.fork)
    -- The last epoch is not `FAR_FUTURE_EPOCH`.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- At epoch ends with epoch + lookahead < last, active unslashed unexited ones exceed ejection.
    (floor : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (getCurrentEpoch before.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        (getCurrentEpoch last.state).toNat →
      ∀ validator ∈ before.state.validators.data, validator.slashed = false →
        validator.exitEpoch = FAR_FUTURE_EPOCH →
        isActiveValidator validator (getCurrentEpoch before.state) = true →
          config.EJECTION_BALANCE < validator.effectiveBalance)
    -- No unslashed validator in `first` has its exit epoch at the last epoch.
    (unexited : ∀ validator ∈ first.state.validators.data, validator.slashed = false →
      validator.exitEpoch ≠ getCurrentEpoch last.state)
    -- State after `processSlot` at `last`.
    {cached : BeaconState preset last.fork} (cachedOk : processSlot last.state = .ok cached) :
    -- `SignersWithinActive` holds at `cached`.
    SignersWithinActive config cached :=
  NoExitAtBoundary.signersWithinActive_of_processSlot
    (noExit_of_unexited (moved_run run notFar fulu early honestRun fun ok member ends soon =>
        floor ok member ends soon) unexited)
    (.of_altair (Nat.le_trans (by decide)
      (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))) _) cachedOk

/-- An epoch-end ejection breaks the boundary condition once an honest run reaches its exit. -/
theorem exists_ejected_not_noExitAtBoundary
    -- Honest run following an epoch-end slot step.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {signing : XmssSigning} {before after last : ForkedBeaconState preset}
    -- The epoch-end slot step from `before` to `after` and subsequent run to `last`.
    (ok : advanceSlotAcross config checks before = .ok after) (run : Run config checks after last)
    -- The run ends before PQ.
    (early : last.fork < .pq)
    -- Every block in the run is honest.
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    -- The step starts at or after Fulu.
    (fulu : .fusaka ≤ before.fork)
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
    -- The ejected record is at `position` in `after`.
    ∃ ejected, after.state.validators.data[position]? = some ejected ∧
      -- Its exit epoch lies past the lookahead window.
      (getCurrentEpoch before.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        ejected.exitEpoch.toNat ∧
      -- With positive withdrawability delay, its exit epoch is finite.
      (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
        ejected.exitEpoch ≠ FAR_FUTURE_EPOCH) ∧
      -- Once the run reaches that epoch, `NoExitAtBoundary` fails.
      (getCurrentEpoch last.state = ejected.exitEpoch → ¬ NoExitAtBoundary last.state) := by
  have forward : before.fork ≤ after.fork := (Step.slot ok).chainStep.fork_le
  have electra : Fork.pectra ≤ before.fork := Nat.le_trans (by decide) fulu
  have afterEarly : after.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) early
  obtain ⟨ejected, foundAfter, late, assignedExit⟩ :=
    ejected_slot electra afterEarly ok ends found unset eligible active low
  refine ⟨ejected, foundAfter, late, assignedExit, fun reached noExit => ?_⟩
  have zero : (0 : Epoch) ≠ FAR_FUTURE_EPOCH := by decide
  have cleanAfter : ejected.slashed = false := by
    simpa only [slashedFlagAt, found, foundAfter, Option.map_some, Option.getD_some, clean]
      using slashedFlagAt_advanceSlotAcross ok position
  obtain ⟨w, foundW, cleanW⟩ := (moved_run (bound := 0) run zero (Nat.le_trans fulu forward)
    early honestRun (fun _ _ _ soon => absurd soon (Nat.not_lt_zero _))).1 position ejected
      foundAfter cleanAfter
  obtain ⟨u, foundU, step⟩ :=
    ((Run.nil.snoc (Step.slot ok)).registryLifecycle (.of_lt_pq afterEarly)).validators position
      validator found
  obtain rfl : u = ejected := Option.some.inj (foundU.symm.trans foundAfter)
  obtain ⟨z, foundZ, rest⟩ := (run.registryLifecycle (.of_lt_pq early)).validators position u foundU
  obtain rfl : z = w := Option.some.inj (foundZ.symm.trans foundW)
  obtain ⟨started, -⟩ := active_iff.mp active
  have assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH := Internal.assigned_of_active active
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
