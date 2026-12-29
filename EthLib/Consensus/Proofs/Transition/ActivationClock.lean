-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.RegistryOutcomes
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Proofs: validator activation timing from Electra

From Electra, finality alone sets when a validator activates, as [EIP-7251] specifies.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus

namespace ActivationClock

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus EpochStage

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {s t : BeaconState preset fork} {a b c : Array Validator}

private abbrev CanJoinQueue (preset : Preset) (v : Validator) :=
  v.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∧ preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance

private theorem absurd_le_lt {a b : Epoch} {p : Prop} (h : a ≤ b) (k : b < a) : p :=
  absurd h (UInt64.not_le.mpr k)

private theorem eq_of_getElem? {a : Array Validator} {i : ℕ} {v w : Validator}
    (h : a[i]? = some v) (k : a[i]? = some w) : v = w :=
  Option.some.inj (h.symm.trans k)

private theorem exists_getElem?_of_size {a b : Array Validator} {i : ℕ} {w : Validator} (z : b.size = a.size) (h : b[i]? = some w) :
    ∃ v, a[i]? = some v := ⟨_, Array.getElem?_eq_getElem (z ▸ (Array.getElem?_eq_some_iff.mp h).1)⟩

private theorem no {p q : Prop} (h : p) (d : ¬p := by dsimp only; decide) : q := absurd h d

/-- Each record keeps both activation fields, or is new with neither set. -/
private def FieldsKept (a b : Array Validator) : Prop := a.size ≤ b.size ∧ ∀ (i : ℕ) (w : Validator), b[i]? = some w →
  (∃ v, a[i]? = some v ∧ w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧ w.activationEpoch = v.activationEpoch) ∨
  a.size ≤ i ∧ w.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∧ w.activationEpoch = FAR_FUTURE_EPOCH

private theorem FieldsKept.refl (a : Array Validator) : FieldsKept a a := ⟨le_rfl, fun _ w h => .inl ⟨w, h, rfl, rfl⟩⟩

private theorem FieldsKept.trans (x : FieldsKept a b) (y : FieldsKept b c) : FieldsKept a c := by
  refine ⟨x.1.trans y.1, fun i w h => ?_⟩
  rcases y.2 i w h with ⟨v, hv, e, f⟩ | ⟨l, n⟩
  · exact e ▸ f ▸ x.2 i v hv
  · exact .inr ⟨x.1.trans l, n⟩

private theorem FieldsKept.keep {p : Epoch → Prop} (k : FieldsKept a b) (z : p FAR_FUTURE_EPOCH) {i : ℕ} {w : Validator}
    (h : b[i]? = some w)
    (f : w.activationEpoch = FAR_FUTURE_EPOCH) (q : ∀ v, a[i]? = some v → v.activationEpoch = FAR_FUTURE_EPOCH → p v.activationEligibilityEpoch) : p w.activationEligibilityEpoch := by
  rcases k.2 i w h with ⟨v, hv, a, b⟩ | ⟨-, a, -⟩
  · exact a ▸ q v hv (b ▸ f)
  · exact a ▸ z

private abbrev StateFieldsKept (s t : BeaconState preset fork) : Prop := FieldsKept s.validators.data t.validators.data

private theorem fieldsKept_refl (s : BeaconState preset fork) : StateFieldsKept s s := .refl _
private theorem fieldsKept_trans {r s t : BeaconState preset fork} (x : StateFieldsKept r s) (y : StateFieldsKept s t) : StateFieldsKept r t := x.trans y

private theorem fieldsKept_of_validators (h : t.validators = s.validators := by rfl) : StateFieldsKept s t := by
  rw [StateFieldsKept, h]
  exact fieldsKept_refl _

private theorem putValidator_data {n : ℕ} {v : Validator} {h} : (s.putValidator n h v).validators.data =
    s.validators.data.set n v h := by simp [BeaconState.putValidator]

private theorem fieldsKept_setValidatorAt {n : ℕ} {o v : Validator} (f : getValidatorAt s n = .ok o)
    (ok : s.setValidatorAt n v = .ok t)
    (e : v.activationEligibilityEpoch = o.activationEligibilityEpoch := by rfl)
    (g : v.activationEpoch = o.activationEpoch := by rfl) : StateFieldsKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  refine ⟨by simp [putValidator_data], fun i w h => .inl ?_⟩
  rw [putValidator_data, Array.getElem?_set] at h
  split at h
  · subst n
    cases h
    exact ⟨o, getValidatorAt_eq_ok_iff.mp f, e, g⟩
  · exact ⟨w, h, rfl, rfl⟩

private theorem fieldsKept_setValidator {n : ValidatorIndex} {o v : Validator} (f : getValidator s n = .ok o)
    (ok : s.setValidator n v = .ok t)
    (e : v.activationEligibilityEpoch = o.activationEligibilityEpoch := by rfl)
    (g : v.activationEpoch = o.activationEpoch := by rfl) : StateFieldsKept s t :=
  fieldsKept_setValidatorAt (by rwa [← getValidator_eq_getValidatorAt]) (by rwa [← setValidator_eq_setValidatorAt]) e g

private theorem fieldsKept_applyPendingDeposit {d : PendingDeposit}
    (ok : applyPendingDeposit config checks s d = .ok t) : StateFieldsKept s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, r⟩ | ⟨_, r⟩
  exacts [fieldsKept_refl _, fieldsKept_of_validators (increaseBalance_validators r), push r]
where
  push {s t : BeaconState preset fork} {p c a} (r : addValidatorToRegistry s p c a = .ok t) : StateFieldsKept s t := by
    rw [StateFieldsKept, addValidatorToRegistry_validators_eq_push r]
    refine ⟨by simp, fun i w h => ?_⟩
    rw [Array.getElem?_push] at h
    split at h
    · cases h
      exact .inr ⟨by omega, rfl, rfl⟩
    · exact .inl ⟨w, h, rfl, rfl⟩

private theorem fieldsKept_initiateValidatorExit {n : ValidatorIndex}
    (ok : initiateValidatorExit config s n = .ok t) : StateFieldsKept s t := by
  obtain ⟨v, f, ⟨_, rfl⟩ | ⟨_, q, _, _, qu, _, w⟩⟩ := initiateValidatorExit_ok ok
  · exact fieldsKept_refl _
  · obtain ⟨_, _, eq⟩ := exitEpochAndUpdateChurnAtFork_eq qu
    have h : q.validators = s.validators := congrArg (·.validators) eq
    exact (fieldsKept_of_validators h).trans (fieldsKept_setValidator ((getValidator_of_validators_eq h n).trans f) w)

private theorem fieldsKept_slashValidator {n : ValidatorIndex} {o}
    (ok : slashValidator config s n o = .ok t) : StateFieldsKept s t := by
  obtain ⟨r, rfl⟩ := slashValidator_ok ok
  refine (fieldsKept_initiateValidatorExit r.exitedOk).trans <| (fieldsKept_setValidator r.validatorOk r.markedOk).trans (fieldsKept_of_validators ?_)
  rw [r.validators_result, increaseBalance_validators r.whistleblowerPaidOk,
    increaseBalance_validators r.raisedOk, decreaseBalance_validators r.loweredOk]

private theorem fieldsKept_processDeposit {d : Deposit}
    (ok : processDeposit config checks s d = .ok t) : StateFieldsKept s t := by
  obtain ⟨_, _, n, _, ap⟩ := processDeposit_ok ok
  refine (fieldsKept_of_validators (t := { s with eth1DepositIndex := n })).trans ?_
  rcases applyDeposit_cases ap with rfl | ⟨_, m, _, rfl | ⟨-, ad⟩, -, rfl⟩ | ⟨_, ad⟩
  exacts [fieldsKept_refl _, fieldsKept_of_validators, (fieldsKept_applyPendingDeposit.push ad).trans (fieldsKept_of_validators (s := m)), fieldsKept_applyPendingDeposit ad]

private theorem fieldsKept_processDepositRequest {e : .pectra ≤ fork} {r : DepositRequest}
    (ok : processDepositRequest s e r = .ok t) : StateFieldsKept s t := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  exact fieldsKept_of_validators

private theorem fieldsKept_processWithdrawalRequest {e : .pectra ≤ fork} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest config s e r = .ok t) : StateFieldsKept s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, x⟩ | ⟨_, _, _, _, x⟩
  · exact fieldsKept_refl _
  · exact fieldsKept_initiateValidatorExit x
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at x
  obtain ⟨_, _, _, _, x⟩ := x
  split at x
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at x
    obtain ⟨_, h, _, _, _, _, rfl⟩ := x
    exact fieldsKept_of_validators (computeExitEpochAndUpdateChurn_earliest h).2.1
  · cases x
    exact fieldsKept_refl _

private theorem fieldsKept_processConsolidationRequest {e : .pectra ≤ fork} {r : ConsolidationRequest}
    (ok : processConsolidationRequest config s e r = .ok t) : StateFieldsKept s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, x⟩ | ⟨_, _, _, _, accepted, x⟩
  · exact fieldsKept_refl _
  · obtain ⟨r, rfl⟩ := switchToCompoundingValidator_steps x
    exact (fieldsKept_setValidator r.validatorOk r.switchedOk).trans
      (fieldsKept_of_validators (congrArg (·.validators) (queueExcessActiveBalance_writes r.queuedOk).choose_spec))
  · obtain ⟨r, rfl⟩ := queueConsolidation_steps x
    exact (fieldsKept_of_validators (t := r.churn.result.1)).trans
      ((fieldsKept_setValidator (s := r.churn.result.1) (getValidator_eq_ok_iff.mpr accepted.sourceAt)
        r.writtenOk).trans fieldsKept_of_validators)

/-- A block changes neither activation field of a validator, and a new one has neither set. -/
private theorem fieldsKept_processBlock {engine : ExecutionEngine preset fork}
    {b : BeaconBlock preset fork} (ok : processBlock config checks engine s b = .ok t) :
    StateFieldsKept s t := by
  let laws : BlockOperationLaws config checks (StateFieldsKept (preset := preset) (fork := fork)) :=
    { refl := fieldsKept_refl
      trans := fieldsKept_trans
      proposerSlashing := fun h => fieldsKept_slashValidator (slashValidator_of_processProposerSlashing h)
      attesterSlashing := fun h => foldlM_slashIfSlashable_rel StateFieldsKept fieldsKept_refl fieldsKept_trans
        (fun _ _ => fieldsKept_slashValidator) (foldlM_slashIfSlashable_of_processAttesterSlashing h)
      attestation := fun h => fieldsKept_of_validators (processAttestation_registry h).1
      deposit := fieldsKept_processDeposit
      initiateValidatorExit := fieldsKept_initiateValidatorExit
      setValidatorAt := fun f h _ e => fieldsKept_setValidatorAt f h (by rw [e]) (by rw [e])
      executionRequests :=
        processExecutionRequests_step_of StateFieldsKept fieldsKept_refl fieldsKept_trans fieldsKept_processDepositRequest fieldsKept_processWithdrawalRequest fieldsKept_processConsolidationRequest }
  exact laws.processBlock (fun st => st.step_of StateFieldsKept fieldsKept_refl fieldsKept_trans
    (fun _ => processParentExecutionPayload_step_of StateFieldsKept fieldsKept_refl fieldsKept_trans (fun _ h => fieldsKept_of_validators h) fieldsKept_processWithdrawalRequest
      fieldsKept_processConsolidationRequest)
    (fun h => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq h; exact fieldsKept_of_validators)
    (fun _ h => fieldsKept_of_validators (processBlockExecution_validators h))
    (fun h => by obtain ⟨_, rfl⟩ := processRandao_eq h; exact fieldsKept_of_validators)
    (fun h => by obtain ⟨_, _, r⟩ := processEth1Data_eq h; exact r ▸ fieldsKept_of_validators))
    (fun h => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq h; exact fieldsKept_of_validators) ok

/-- A stage of an epoch other than the registry updates does neither. -/
private theorem fieldsKept_epochStage {k : EpochStage} (a : k ≠ .registry) (ok : action config checks k s = .ok t) :
    StateFieldsKept s t := by
  have e := EpochStage.action_cases.mp ok
  cases k
  case registry => exact absurd rfl a
  case pendingDeposits =>
    simp only [EpochStage.Edge] at e
    split at e
    · exact processPendingDeposits_of StateFieldsKept fieldsKept_refl fieldsKept_trans fieldsKept_applyPendingDeposit (fun _ _ _ => fieldsKept_of_validators) e
    · cases e
      exact fieldsKept_refl _
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (StateFieldsKept s) (fun _ _ _ x ok => x.trans ?_) (.refl _) e
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, f, _, _, _, _, w⟩ := ok
    exact fieldsKept_setValidatorAt f w
  all_goals exact fieldsKept_of_validators (e.validators_eq ⟨nofun, nofun, nofun⟩)

/-- The stages after justification keep the finalized checkpoint. -/
private theorem finalized_epochTrace {l : List EpochStage} (o : ∀ k ∈ l, k ≠ .justification)
    (tc : EpochTrace (action config checks) l s t) :
    t.finalizedCheckpoint = s.finalizedCheckpoint := by
  refine tc.transport (fun (s t : BeaconState preset fork) => t.finalizedCheckpoint = s.finalizedCheckpoint)
    (fun _ => rfl) (fun x y => y.trans x) fun k m s t ok => ?_
  have e := EpochStage.action_cases.mp ok
  by_cases p : k = .pendingDeposits ∨ k = .payments ∨ k = .participation
  · rcases p with rfl | rfl | rfl <;> simp only [EpochStage.Edge] at e <;> split at e
    · exact (frame_processPendingDeposits e).finalized
    · exact e ▸ rfl
    · exact (frame_processBuilderPendingPayments e).finalized
    · exact e ▸ rfl
    · subst e; exact (frame_processParticipationFlagUpdates _ _).finalized
    · exact (frame_processParticipationRecordUpdates e).finalized
  · simp only [not_or] at p
    exact (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge ⟨o k m, p.2.1, p.2.2, p.1⟩ ok).finalized

/-- A slot inside an epoch keeps the registry, and an epoch-ending slot runs registry updates. -/
private theorem advanceSlot_cases (ok : advanceSlot config checks s = .ok t) (inv : Invariant s) :
    t.validators = s.validators ∧ t.finalizedCheckpoint = s.finalizedCheckpoint ∧ getCurrentEpoch t = getCurrentEpoch s ∨
    ∃ b a : BeaconState preset fork, b.validators = s.validators ∧
      getCurrentEpoch b = getCurrentEpoch s ∧ processRegistryUpdates config b = .ok a ∧ StateFieldsKept a t ∧ t.finalizedCheckpoint = b.finalizedCheckpoint ∧ b.finalizedCheckpoint.epoch ≤ getCurrentEpoch s ∧
      (getCurrentEpoch t).toNat = (getCurrentEpoch s).toNat + 1 := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, eq⟩ := processSlot_ok run.cachedOk
  have epochOf := getCurrentEpoch_toNat run.result
  change _ = run.next.toNat / _ at epochOf
  rw [run.next_toNat, Nat.succ_div, ← run.next_toNat, ← getCurrentEpoch_toNat] at epochOf
  have dv : preset.SLOTS_PER_EPOCH.toNat ∣ run.next.toNat ↔
      run.next % preset.SLOTS_PER_EPOCH = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, Nat.dvd_iff_mod_eq_zero]
    rfl
  simp only [dv] at epochOf
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨z, eO⟩ | ⟨z, eO⟩
  · rw [ite_eq_left z] at epochOf
    have tc := processEpoch_trace eO
    rw [epochStages_eq_cut .registry] at tc
    obtain ⟨b, a, pre, reg, post⟩ := EpochTrace.cut.mp tc
    have inv := (frame_processSlot run.cachedOk).invariant inv
    change EpochTrace _ (.justification :: [.inactivity, .rewards]) _ _ at pre
    obtain _ | ⟨j, pre⟩ := pre
    obtain ⟨⟨o1, o2⟩, -, o3, sl, va, -⟩ :=
      processJustificationAndFinalization_invariant inv.ordered inv.settled (EpochStage.action_cases.mp j)
    have o : ∀ k ∈ [EpochStage.inactivity, .rewards],
        (k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧ k ≠ .pendingDeposits) ∧
        k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances := by decide
    have w := pre.transport MutatorFrame (fun _ => mutatorEpochFrameLaws.refl _)
      mutatorEpochFrameLaws.trans fun k m _ _ ok => mutatorEpochFrameLaws.epochEdge (o k m).1 ok
    have v := pre.transport (fun (s t : BeaconState preset fork) => t.validators = s.validators)
      (fun _ => rfl) (fun x y => y.trans x) fun k m _ _ ok => (EpochStage.action_cases.mp ok).validators_eq (o k m).2
    have cs : getCurrentEpoch run.cached = getCurrentEpoch s := by rw [eq]; rfl
    refine .inr ⟨b, a, by rw [v, va, eq], ?_, EpochStage.action_cases.mp reg, ?_,
      finalized_epochTrace (t := run.epoched) (l := .registry :: stagesAfter .registry) (by decide)
        (.cons reg post), ?_, epochOf⟩
    · rw [← cs, getCurrentEpoch, w.slot, sl]
      rfl
    · exact show StateFieldsKept a run.epoched from
        post.transport StateFieldsKept fieldsKept_refl fieldsKept_trans fun k m _ _ ok => fieldsKept_epochStage (by rintro rfl; revert m; decide) ok
    · rw [w.finalized, ← cs]
      exact UInt64.le_trans o1 (UInt64.le_trans o2 o3)
  · rw [ite_eq_right z, Nat.add_zero] at epochOf
    exact .inl ⟨by rw [AdvanceSlotRun.result, eO, eq], by rw [AdvanceSlotRun.result, eO, eq],
      UInt64.toNat_inj.mp epochOf⟩

variable {x y z : ForkedBeaconState preset}

private abbrev validatorsOf (x : ForkedBeaconState preset) : Array Validator := x.state.validators.data
private abbrev epochOf (x : ForkedBeaconState preset) : ℕ := (getCurrentEpoch x.state).toNat
private abbrev finalizedOf (x : ForkedBeaconState preset) : Epoch := x.state.finalizedCheckpoint.epoch
private abbrev lookaheadOf (preset : Preset) : ℕ := preset.MAX_SEED_LOOKAHEAD.toNat

/-- The registry updates and later stages of the epoch `e`, which leave the finalized epoch `f`. -/
private def RegistryUpdateOutcome (preset : Preset) (e : ℕ) (f : Epoch) (a b : Array Validator) : Prop :=
  a.size ≤ b.size ∧ ∀ (i : ℕ) (w : Validator), b[i]? = some w →
  (w.activationEpoch = FAR_FUTURE_EPOCH → f < w.activationEligibilityEpoch) ∧
  ((∃ v, a[i]? = some v ∧ (w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧ w.activationEpoch = v.activationEpoch ∧ ¬CanJoinQueue preset v ∨ v.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∧ w.activationEpoch = v.activationEpoch ∧
        w.activationEligibilityEpoch.toNat = e + 1 ∨
      w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧ v.activationEpoch = FAR_FUTURE_EPOCH ∧ w.activationEpoch.toNat = e + 1 + lookaheadOf preset ∧ w.activationEligibilityEpoch ≤ f)) ∨
  a.size ≤ i ∧ w.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∧ w.activationEpoch = FAR_FUTURE_EPOCH)

/-- From Electra the registry updates activate every validator whose eligibility is finalized. -/
private theorem registryUpdates_outcome (e : .pectra ≤ fork) (ok : processRegistryUpdates config s = .ok t) (f : s.finalizedCheckpoint.epoch ≤ getCurrentEpoch s)
    (g : (getCurrentEpoch s).toNat + 1 + lookaheadOf preset < 2 ^ 64 - 1) :
    RegistryUpdateOutcome preset (getCurrentEpoch s).toNat s.finalizedCheckpoint.epoch s.validators.data t.validators.data := by
  obtain ⟨A, aO, h⟩ := processRegistryUpdates_cases_of_electra e ok
  have av := (computeActivationExitEpoch_ok_iff.mp aO).2
  have sz := (sameSizes_processRegistryUpdates ok).1
  refine ⟨sz.ge, fun i w hw => ?_⟩
  obtain ⟨v, hv⟩ := exists_getElem?_of_size sz hw
  obtain ⟨w', hw', o⟩ := h i v hv
  obtain rfl := eq_of_getElem? hw hw'
  have q (h : isEligibleForActivationQueue preset fork v = false) : ¬CanJoinQueue preset v := by
    simpa [isEligibleForActivationQueue, e] using h
  have act := @Internal.assigned_of_active v (getCurrentEpoch s)
  rcases o with ⟨a, n, nO, rfl⟩ | ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, x, y, rfl, -⟩ |
    ⟨a, -, c, rfl⟩ | ⟨a, -, c, rfl⟩
  · have nv := (addChecked_ok_iff.mp nO).2
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at a
    exact ⟨fun _ => UInt64.lt_iff_toNat_lt.mpr (nv.symm ▸ Nat.lt_succ_of_le (UInt64.le_iff_toNat_le.mp f) : _ < n.toNat),
      .inl ⟨v, hv, .inr (.inl ⟨a.1, rfl, nv⟩)⟩⟩
  iterate 2 · exact ⟨fun z => absurd z (act b), .inl ⟨_, hv, .inl ⟨rfl, rfl, q a⟩⟩⟩
  · simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    exact ⟨fun z => absurd ((congrArg (·.toNat) z).symm.trans av) (Nat.ne_of_gt g),
      .inl ⟨v, hv, .inr (.inr ⟨rfl, c.2, av, c.1⟩)⟩⟩
  · refine ⟨fun z => ?_, .inl ⟨_, hv, .inl ⟨rfl, rfl, q a⟩⟩⟩
    simpa [isEligibleForActivation, z] using c

private theorem dencun_of_next_electra {g k : Fork} (h : (config.nextConsensusFork g).map Prod.fst = some k) :
    g < .pectra → .pectra ≤ k → g = .dencun := by
  cases g <;> cases h <;> (dsimp only; decide)

/-- From Electra an upgrade changes neither activation field. -/
private theorem fieldsKept_upgradeNext {z : {z : ForkedBeaconState preset // x.fork < z.fork}} (e : .pectra ≤ x.fork)
    (ok : upgradeNext config checks x = .ok z) : FieldsKept (validatorsOf x) (validatorsOf z.val) := by
  rw [validatorsOf, validatorsOf, upgradeNext_validators_of_electra e ok]
  exact FieldsKept.refl _

/-- The upgrade to Electra empties the activation queue. -/
private theorem eligibility_farFuture_of_upgradeToElectra {z : {z : ForkedBeaconState preset // x.fork < z.fork}} (e : x.fork < .pectra)
    (ok : upgradeNext config checks x = .ok z) (l : .pectra ≤ z.val.fork) {i : ℕ} {w : Validator}
    (h : (validatorsOf z.val)[i]? = some w) (f : w.activationEpoch = FAR_FUTURE_EPOCH) : w.activationEligibilityEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨g, s⟩ := x
  obtain rfl : g = .dencun := dencun_of_next_electra (upgradeNext_fork ok) e l
  obtain ⟨u, uO, ⟨⟩⟩ := bind_ok_iff.mp ok
  simp only [upgradeToElectra, bind_ok_iff] at uO
  obtain ⟨_, -, _, -, _, -, _, -, m, a, b⟩ := uO
  have go {l : List ValidatorIndex} {t u : BeaconState preset .pectra}
      (p : ∀ (i : ℕ) (w : Validator), t.validators.data[i]? = some w → w.activationEpoch = FAR_FUTURE_EPOCH →
        w.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∨ i.toUInt64 ∈ l)
      (h : l.foldlM (fun s i => queuePreActivation s (by decide) i) t = .ok u) :
      ∀ (i : ℕ) (w : Validator), u.validators.data[i]? = some w → w.activationEpoch = FAR_FUTURE_EPOCH → w.activationEligibilityEpoch = FAR_FUTURE_EPOCH := by
    induction l generalizing t with
    | nil => cases h; simpa using p
    | cons n l ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨q, o, h⟩ := bind_ok_iff.mp h
      refine ih (fun i w h z => ?_) h
      simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at o
      obtain ⟨v, f, _, -, _, -, _, s1, _, s2, rfl⟩ := o
      obtain ⟨_, rfl⟩ := setBalance_ok s1
      obtain ⟨il, rfl⟩ := setValidator_ok s2
      have ib := (Array.getElem?_eq_some_iff.mp h).1
      rw [putValidator_data] at h ib
      simp only [Array.getElem?_set, Array.size_set] at h ib
      split at h
      · cases h
        exact .inl rfl
      · rename_i ne
        refine (p i w h z).imp_right fun h => (List.mem_cons.mp h).resolve_left fun h => ne ?_
        rw [← h, toNat_toUInt64
          (ib.trans_le ((t.validators.size_le (by decide)).trans (UInt64.toNat_lt _).le))]
  have c : StateFieldsKept m u := foldlM_ok_rel StateFieldsKept fieldsKept_refl fieldsKept_trans (fun _ _ _ o => by
      rcases queueCompoundingExcess_cases o with rfl | ⟨_, -, -, o⟩
      · exact fieldsKept_refl _
      · exact fieldsKept_of_validators (congrArg (·.validators) (queueExcessActiveBalance_writes o).choose_spec)) b
  refine c.keep (p := (· = FAR_FUTURE_EPOCH)) rfl h f (go (fun i w h z => .inr ?_) a i)
  simp only [preActivationIndices, List.mem_map, List.mem_mergeSort, List.mem_filter]
  exact ⟨(w, i), ⟨List.mem_zipIdx_iff_getElem?.mpr (by simpa using h), by simpa using z⟩, rfl⟩

private theorem invariant_of_run (gen : Genesis config checks x) (r : Run config checks x y) :
    Invariant y.state :=
  r.invariant gen.invariant

private theorem electra_le_of_run (e : .pectra ≤ x.fork) (r : Run config checks x y) : .pectra ≤ y.fork := by
  induction r with
  | nil => exact e
  | snoc _ st ih => exact Nat.le_trans ih st.chainStep.fork_le

/-- Finality passes an epoch in one slot of the run. -/
private theorem exists_slot_finalizing {q : Epoch} (tail : Run config checks x y) (a : finalizedOf x < q) (b : q ≤ finalizedOf y) :
    ∃ (m n : ForkedBeaconState preset) (_ : Run config checks x m)
      (_ : advanceSlotAcross config checks m = .ok n) (_ : Run config checks n y),
      finalizedOf m < q ∧ q ≤ finalizedOf n := by
  induction tail with
  | nil => exact absurd_le_lt b a
  | @snoc m y pre st ih =>
    by_cases c : q ≤ finalizedOf m
    · obtain ⟨m', n, r, ok, r', d⟩ := ih c
      exact ⟨m', n, r, ok, r'.snoc st, d⟩
    rcases st with ok | ⟨_, _, _, ok⟩
    · exact ⟨m, y, pre, ok, .nil, UInt64.not_le.mp c, b⟩
    · obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      rw [show finalizedOf _ = _ from congrArg (·.epoch) (frame_processBlock br.processedOk).finalized] at b
      exact absurd b c

private theorem finalized_le_epoch (inv : Invariant x.state) : (finalizedOf x).toNat ≤ epochOf x :=
  UInt64.le_iff_toNat_le.mp <| UInt64.le_trans inv.ordered.1 <| UInt64.le_trans inv.ordered.2 <| UInt64.le_trans inv.settled (getPreviousEpoch_le _)

section
variable (h : 1 < preset.SLOTS_PER_EPOCH.toNat ∧ preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 62)
  (gen : Genesis config checks z)
include h

private theorem activation_room (s : BeaconState preset fork) : (getCurrentEpoch s).toNat + 1 + lookaheadOf preset < 2 ^ 64 - 1 := by
  have a := getCurrentEpoch_toNat s
  have b := Nat.div_le_div_left (c := 2) (a := s.slot.toNat) h.1 (by decide)
  have := s.slot.toNat_lt
  have := h.2
  dsimp [lookaheadOf]
  omega

private theorem finalized_lt_farFuture (inv : Invariant x.state) : finalizedOf x < FAR_FUTURE_EPOCH := UInt64.lt_iff_toNat_lt.mpr <| by
    have := finalized_le_epoch inv
    have : epochOf x + 1 + _ < _ := activation_room h x.state
    change _ < 2 ^ 64 - 1
    omega

private theorem step_cases (e : .pectra ≤ x.fork) (inv : Invariant x.state)
    (iy : Invariant y.state) (st : Step config checks x y) :
    FieldsKept (validatorsOf x) (validatorsOf y) ∧ epochOf y = epochOf x ∧ finalizedOf y = finalizedOf x ∨
    RegistryUpdateOutcome preset (epochOf x) (finalizedOf y) (validatorsOf x) (validatorsOf y) ∧ epochOf y = epochOf x + 1 ∧ (finalizedOf y).toNat ≤ epochOf x := by
  rcases st with ok | ⟨_, _, _, ok⟩
  swap
  · obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
    have f := frame_processBlock br.processedOk
    exact .inl ⟨fieldsKept_processBlock br.processedOk, by simp only [epochOf, getCurrentEpoch, f.slot], congrArg (·.epoch) f.finalized⟩
  obtain ⟨g, s⟩ := x
  obtain ⟨t, sO, uO⟩ := bind_ok_iff.mp ok
  change processUpgrades config checks ⟨g, t⟩ = _ at uO
  have u1 : epochOf y = (getCurrentEpoch t).toNat := by rw [epochOf, getCurrentEpoch, processUpgrades_slot uO]; rfl
  have u2 : finalizedOf y = t.finalizedCheckpoint.epoch := congrArg (·.epoch) (processUpgrades_finalized uO)
  have k : FieldsKept t.validators.data (validatorsOf y) := (processUpgrades_induction
    (property := fun z => .pectra ≤ z.fork ∧ FieldsKept t.validators.data (validatorsOf z)) (fun {p q} w ok =>
      ⟨Nat.le_trans w.1 q.property.le, w.2.trans (fieldsKept_upgradeNext w.1 ok)⟩)
    (forked := ⟨g, t⟩) ⟨e, .refl _⟩ uO).2
  have lt := finalized_lt_farFuture h iy
  rcases advanceSlot_cases sO inv with ⟨v, f, p⟩ | ⟨b, a, v, p, reg, r, f, le, q⟩
  · exact .inl ⟨by rwa [v] at k, u1.trans (congrArg (·.toNat) p), u2.trans (congrArg (·.epoch) f)⟩
  · have w := registryUpdates_outcome e reg (by rwa [p]) (activation_room h b)
    rw [p, v, ← f, ← u2] at w
    have k := r.trans k
    refine .inr ⟨⟨w.1.trans k.1, fun i c h => ?_⟩, u1.trans q, by rw [u2, f]; exact UInt64.le_iff_toNat_le.mp le⟩
    rcases k.2 i c h with ⟨v, hv, p, q⟩ | ⟨l, p, q⟩
    · exact p ▸ q ▸ w.2 i v hv
    · exact ⟨fun _ => p ▸ lt, .inr ⟨w.1.trans l, p, q⟩⟩

include gen in
/-- From Electra a validator with no activation epoch has an eligibility that is not finalized. -/
private theorem finalized_lt_eligibility_of_unassigned (r : Run config checks z y) (e : .pectra ≤ y.fork) {i : ℕ} {w : Validator}
    (hw : (validatorsOf y)[i]? = some w) (f : w.activationEpoch = FAR_FUTURE_EPOCH) :
    finalizedOf y < w.activationEligibilityEpoch := by
  induction r generalizing i w with
  | nil =>
    rw [gen.phase0] at e
    exact absurd e (by decide)
  | @snoc x z pre st ih =>
    have inv := invariant_of_run gen pre
    have iz := invariant_of_run gen (pre.snoc st)
    by_cases l : .pectra ≤ x.fork
    · rcases step_cases h l inv iz st with ⟨k, -, q⟩ | ⟨k, -⟩
      · exact k.keep (finalized_lt_farFuture h iz) hw f fun _ hv f => q ▸ ih l hv f
      · exact (k.2 i w hw).1 f
    rcases st with ok | ⟨_, _, _, ok⟩
    swap
    · exact absurd e l
    obtain ⟨g, s⟩ := x
    obtain ⟨t, sO, uO⟩ := bind_ok_iff.mp ok
    change processUpgrades config checks ⟨g, t⟩ = _ at uO
    rw [processUpgrades_induction (property := fun z => .pectra ≤ z.fork → ∀ (i : ℕ) (w : Validator), (validatorsOf z)[i]? = some w →
        w.activationEpoch = FAR_FUTURE_EPOCH → w.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
      (fun {p q} w ok l i w' hw f => by
        by_cases n : .pectra ≤ p.fork
        · exact (fieldsKept_upgradeNext n ok).keep (p := (· = FAR_FUTURE_EPOCH)) rfl hw f (w n i)
        · exact eligibility_farFuture_of_upgradeToElectra (Nat.lt_of_not_le n) ok l hw f)
      (forked := ⟨g, t⟩) (fun e => absurd e l) uO e i w hw f]
    exact finalized_lt_farFuture h iz

variable (r : Run config checks z x) (e : .pectra ≤ x.fork) (tail : Run config checks x y)
include gen r e tail

/-- A record whose eligibility was finalized at `x` was there with the same two fields. -/
private theorem fields_of_eligibility_finalized : epochOf x ≤ epochOf y ∧ ∀ {i : ℕ} {w : Validator}, (validatorsOf y)[i]? = some w → w.activationEligibilityEpoch ≤ finalizedOf x →
      ∃ v, (validatorsOf x)[i]? = some v ∧ w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧ w.activationEpoch = v.activationEpoch := by
  have inv := invariant_of_run gen r
  have new {w : Validator} {p : Prop} (a : w.activationEligibilityEpoch = FAR_FUTURE_EPOCH) (b : w.activationEligibilityEpoch ≤ finalizedOf x) : p := absurd_le_lt (a ▸ b) (finalized_lt_farFuture h inv)
  induction tail with
  | nil => exact ⟨le_rfl, fun hw _ => ⟨_, hw, rfl, rfl⟩⟩
  | @snoc m y pre st ih =>
    rcases step_cases h (electra_le_of_run e pre) (invariant_of_run gen (r.append pre)) (invariant_of_run gen ((r.append pre).snoc st)) st with
      ⟨k, p, -⟩ | ⟨k, p, -⟩
    · refine ⟨p ▸ ih.1, fun {i w} hw f => ?_⟩
      rcases k.2 i w hw with ⟨v, hv, a, b⟩ | ⟨-, a, -⟩
      · exact a ▸ b ▸ ih.2 hv (a ▸ f)
      · exact new a f
    · refine ⟨p ▸ Nat.le_succ_of_le ih.1, fun {i w} hw f => ?_⟩
      rcases (k.2 i w hw).2 with ⟨v, hv, ⟨a, b, -⟩ | ⟨-, -, c⟩ | ⟨a, b, -⟩⟩ | ⟨-, a, -⟩
      · exact a ▸ b ▸ ih.2 hv (a ▸ f)
      · exact absurd ((c ▸ UInt64.le_iff_toNat_le.mp f).trans (finalized_le_epoch inv)) (Nat.not_le.mpr (Nat.lt_succ_of_le ih.1))
      · obtain ⟨u, hu, c, d⟩ := ih.2 hv (a ▸ f)
        exact absurd_le_lt (c ▸ a ▸ f) (finalized_lt_eligibility_of_unassigned h gen r e hu (d ▸ b))
      · exact new a f

/-- A validator that can join the queue does so at the end of the epoch. -/
private theorem eligibility_of_canJoinQueue {i : ℕ} {v w : Validator} (hv : (validatorsOf x)[i]? = some v) (hw : (validatorsOf y)[i]? = some w)
    (a : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH) (b : preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance) :
    if epochOf y = epochOf x then w.activationEligibilityEpoch = FAR_FUTURE_EPOCH else w.activationEligibilityEpoch.toNat = epochOf x + 1 := by
  have il := (Array.getElem?_eq_some_iff.mp hv).1
  induction tail generalizing w with
  | nil =>
    simpa [← eq_of_getElem? hv hw] using a
  | @snoc m y pre st ih =>
    have im : i < m.state.validators.data.size := by
      have sz : ∀ {a b : ForkedBeaconState preset}, Run config checks a b → .pectra ≤ a.fork →
          Run config checks z a → a.state.validators.data.size ≤ b.state.validators.data.size := by
        intro a b rab ea rga
        induction rab with
        | nil => exact le_rfl
        | snoc pre' st' ih' =>
          have hst := step_cases h (electra_le_of_run ea pre') (invariant_of_run gen (rga.append pre'))
            (invariant_of_run gen ((rga.append pre').snoc st')) st'
          rcases hst with ⟨k', -, -⟩ | ⟨k', -, -⟩
          · exact ih'.trans k'.1
          · exact ih'.trans k'.1
      exact il.trans_le (sz pre e r)
    have hm := Array.getElem?_eq_getElem im
    have ih := ih hm
    have le := (fields_of_eligibility_finalized h gen r e pre).1
    have iy := invariant_of_run gen ((r.append pre).snoc st)
    rcases step_cases h (electra_le_of_run e pre) (invariant_of_run gen (r.append pre)) iy st with ⟨k, p, -⟩ | ⟨k, p, -⟩
    · rcases k.2 i w hw with ⟨u, hu, c, -⟩ | ⟨l, -⟩
      · obtain rfl := eq_of_getElem? hm hu
        rwa [c, p]
      · exact absurd im (Nat.not_lt_of_le l)
    rw [ite_eq_right (by omega)]
    rcases (k.2 i w hw).2 with ⟨u, hu, o⟩ | ⟨l, -⟩
    swap
    · exact absurd im (Nat.not_lt_of_le l)
    obtain rfl := eq_of_getElem? hm hu
    by_cases s : epochOf m = epochOf x
    · rw [ite_eq_left s] at ih
      have ef := pre.effectiveKept_of_same_epoch (UInt64.toNat_inj.mp s) i il
      simp only [effectiveAt, show m.state.validators.data[i]? = _ from hm,
        show x.state.validators.data[i]? = _ from hv] at ef
      have ef : _ = v.effectiveBalance := UInt64.toNat_inj.mp ef
      rcases o with ⟨-, -, c⟩ | ⟨-, -, c⟩ | ⟨c, -, -, d⟩
      · exact absurd ⟨ih, ef ▸ b⟩ c
      · exact c.trans (by rw [s])
      · rw [c, ih] at d
        exact absurd_le_lt d (finalized_lt_farFuture h iy)
    · rw [ite_eq_right s] at ih
      rcases o with ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩
      · rwa [c]
      · rw [c] at ih
        exact absurd ih (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (activation_room h x.state)))
      · rwa [c]

end

private theorem core_results
    -- An epoch has at least two slots.
    (h1 : 1 < preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead stays below `2^62`.
    (h2 : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 62)
    {genesis start now : ForkedBeaconState preset}
    -- The run starts from genesis.
    (gen : Genesis config checks genesis)
    -- The run reaches `start` from genesis.
    (r : Run config checks genesis start)
    -- The starting state is at Electra or later.
    (e : .pectra ≤ start.fork)
    -- The run continues from `start` to `now`.
    (tail : Run config checks start now)
    {place : ℕ} {w : Validator}
    -- The validator stands at `place` in `now`.
    (hw : now.state.validators.data[place]? = some w) :
    -- Finite activation holds exactly when eligibility is finalized.
    (w.activationEpoch ≠ FAR_FUTURE_EPOCH ↔
      w.activationEligibilityEpoch ≤ now.state.finalizedCheckpoint.epoch) ∧
    -- The finalizing slot advances the epoch by one and sets the activation epoch.
    (∀ {before after : ForkedBeaconState preset}, Run config checks start before →
      advanceSlotAcross config checks before = .ok after → Run config checks after now →
      before.state.finalizedCheckpoint.epoch < w.activationEligibilityEpoch →
      w.activationEligibilityEpoch ≤ after.state.finalizedCheckpoint.epoch →
      (getCurrentEpoch after.state).toNat = (getCurrentEpoch before.state).toNat + 1 ∧
        w.activationEpoch.toNat =
          (getCurrentEpoch after.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) ∧
    -- An unfinalized validator activates only through a slot that finalizes its eligibility.
    (start.state.finalizedCheckpoint.epoch < w.activationEligibilityEpoch →
      w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      ∃ (before after : ForkedBeaconState preset) (_ : Run config checks start before)
        (_ : advanceSlotAcross config checks before = .ok after)
        (_ : Run config checks after now),
        before.state.finalizedCheckpoint.epoch < w.activationEligibilityEpoch ∧
          w.activationEligibilityEpoch ≤ after.state.finalizedCheckpoint.epoch) ∧
    -- Activation preserves eligibility order for validators unfinalized at `start`.
    (start.state.finalizedCheckpoint.epoch < w.activationEligibilityEpoch →
      ∀ {other : ℕ} {u : Validator}, now.state.validators.data[other]? = some u →
      w.activationEligibilityEpoch ≤ u.activationEligibilityEpoch →
      w.activationEpoch ≤ u.activationEpoch) ∧
    -- A funded validator outside the queue at `start` becomes eligible in the next epoch.
    (∀ {v : Validator}, start.state.validators.data[place]? = some v →
      v.activationEligibilityEpoch = FAR_FUTURE_EPOCH →
      preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance →
      (getCurrentEpoch start.state).toNat < (getCurrentEpoch now.state).toNat →
      w.activationEligibilityEpoch.toNat = (getCurrentEpoch start.state).toNat + 1) := by
  have h := And.intro h1 h2
  have two {m n : ForkedBeaconState preset} (p : Run config checks start m)
      (ok : advanceSlotAcross config checks m = .ok n) (q : Run config checks n now) {i : ℕ} {w : Validator}
      (hw : (validatorsOf now)[i]? = some w) (a : finalizedOf m < w.activationEligibilityEpoch) (b : w.activationEligibilityEpoch ≤ finalizedOf n) :
      epochOf n = epochOf m + 1 ∧ w.activationEpoch.toNat = epochOf n + lookaheadOf preset := by
    have s := Step.slot ok
    have rm := r.append p
    have rn := rm.snoc s
    have en := electra_le_of_run e (p.snoc s)
    obtain ⟨v, hv, c, d⟩ := (fields_of_eligibility_finalized h gen rn en q).2 hw b
    rw [c] at a b
    rw [d]
    have ir := invariant_of_run gen rn
    rcases step_cases h (electra_le_of_run e p) (invariant_of_run gen rm) ir s with ⟨-, -, f⟩ | ⟨k, p, l⟩
    · exact absurd_le_lt (f ▸ b) a
    refine ⟨p, ?_⟩
    have b' := UInt64.le_iff_toNat_le.mp b
    rcases (k.2 i v hv).2 with ⟨u, hu, ⟨x, y, -⟩ | ⟨-, -, x⟩ | ⟨-, -, x, -⟩⟩ | ⟨-, x, -⟩
    · by_cases z : u.activationEpoch = FAR_FUTURE_EPOCH
      · exact absurd_le_lt b ((k.2 i v hv).1 (y.trans z))
      · exact absurd_le_lt (x ▸ rm.eligibility_le_finalized gen i u hu z) a
    · omega
    · exact p.symm ▸ x
    · exact absurd_le_lt (x ▸ b) (finalized_lt_farFuture h ir)
  have run := r.append tail
  have en := electra_le_of_run e tail
  have fz {i : ℕ} {w : Validator} (hw : (validatorsOf now)[i]? = some w) : w.activationEpoch ≠ FAR_FUTURE_EPOCH ↔ w.activationEligibilityEpoch ≤ finalizedOf now :=
    ⟨run.eligibility_le_finalized gen i w hw, fun a b => absurd_le_lt a (finalized_lt_eligibility_of_unassigned h gen run en hw b)⟩
  refine ⟨fz hw, fun p ok q => two p ok q hw, fun a b => exists_slot_finalizing tail a ((fz hw).mp b),
    fun a {j u} hu b => ?_, fun {v} hv a b c => ?_⟩
  · by_cases z : u.activationEpoch = FAR_FUTURE_EPOCH
    · exact UInt64.le_iff_toNat_le.mpr (show _ ≤ u.activationEpoch.toNat from z ▸ Nat.le_of_lt_succ w.activationEpoch.toNat_lt)
    obtain ⟨m, n, p, ok, q, c, d⟩ := exists_slot_finalizing tail (UInt64.lt_of_lt_of_le a b) ((fz hu).mp z)
    have p' := p.snoc (.slot ok)
    obtain ⟨m', n', o, ok', o', c', d'⟩ := exists_slot_finalizing p' a (UInt64.le_trans b d)
    have k := (fields_of_eligibility_finalized h gen (r.append (o.snoc (.slot ok'))) (electra_le_of_run e (o.snoc (.slot ok'))) o').1
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [(two o ok' (o'.append q) hw c' d').2, (two p ok q hu c d).2]
    omega
  · exact (ite_eq_right (Nat.ne_of_gt c)).mp (eligibility_of_canJoinQueue h gen r e tail hv hw a b)

end ActivationClock

/-- From Electra, activation is finite exactly when eligibility is finalized. -/
theorem Run.activationEpoch_ne_farFuture_iff
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {genesis start now : ForkedBeaconState preset}
    -- An epoch has at least two slots.
    (slots : 1 < preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead stays below `2^62`.
    (lookahead : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 62)
    -- The run starts from genesis.
    (gen : Genesis config checks genesis)
    -- The run reaches `start` from genesis.
    (prefixRun : Run config checks genesis start)
    -- The starting state is at Electra or later.
    (electra : .pectra ≤ start.fork)
    -- The run continues from `start` to `now`.
    (tail : Run config checks start now)
    -- The validator stands at `place` in the current registry.
    {place : ℕ} {w : Validator} (found : now.state.validators.data[place]? = some w) :
    -- Its activation epoch is finite exactly when its eligibility epoch is finalized.
    w.activationEpoch ≠ FAR_FUTURE_EPOCH ↔
      w.activationEligibilityEpoch ≤ now.state.finalizedCheckpoint.epoch :=
  (ActivationClock.core_results slots lookahead gen prefixRun electra tail found).1

/-- The slot finalizing eligibility starts an epoch and sets activation to the lookahead past it. -/
theorem Run.activationEpoch_of_finalizing_slot
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {genesis start before after now : ForkedBeaconState preset}
    -- An epoch has at least two slots.
    (slots : 1 < preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead stays below `2^62`.
    (lookahead : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 62)
    -- The run starts from genesis.
    (gen : Genesis config checks genesis)
    -- The run reaches `start` from genesis.
    (prefixRun : Run config checks genesis start)
    -- The starting state is at Electra or later.
    (electra : .pectra ≤ start.fork)
    -- The run reaches `before` from `start`.
    (toBefore : Run config checks start before)
    -- A single slot step advances `before` to `after`.
    (step : advanceSlotAcross config checks before = .ok after)
    -- The run continues from `after` to `now`.
    (fromAfter : Run config checks after now)
    -- The validator stands at `place` in the current registry.
    {place : ℕ} {w : Validator} (found : now.state.validators.data[place]? = some w)
    -- Its eligibility epoch was not yet finalized at `before`.
    (beforeUnfinalized : before.state.finalizedCheckpoint.epoch < w.activationEligibilityEpoch)
    -- Its eligibility epoch is finalized at `after`.
    (afterFinalized : w.activationEligibilityEpoch ≤ after.state.finalizedCheckpoint.epoch) :
    -- The step advances the epoch by one.
    (getCurrentEpoch after.state).toNat = (getCurrentEpoch before.state).toNat + 1 ∧
      -- The validator's activation epoch is the seed lookahead past that new epoch.
      w.activationEpoch.toNat =
        (getCurrentEpoch after.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat :=
  (ActivationClock.core_results slots lookahead gen prefixRun electra
    ((toBefore.snoc (.slot step)).append fromAfter) found).2.1
    toBefore step fromAfter beforeUnfinalized afterFinalized

/-- An unfinalized Electra validator activates only through a finalizing slot. -/
theorem Run.exists_finalizing_slot_of_activationEpoch_ne_farFuture
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {genesis start now : ForkedBeaconState preset}
    -- An epoch has at least two slots.
    (slots : 1 < preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead stays below `2^62`.
    (lookahead : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 62)
    -- The run starts from genesis.
    (gen : Genesis config checks genesis)
    -- The run reaches `start` from genesis.
    (prefixRun : Run config checks genesis start)
    -- The starting state is at Electra or later.
    (electra : .pectra ≤ start.fork)
    -- The run continues from `start` to `now`.
    (tail : Run config checks start now)
    -- The validator stands at `place` in the current registry.
    {place : ℕ} {w : Validator} (found : now.state.validators.data[place]? = some w)
    -- Its eligibility was not yet finalized at the start of the tail.
    (unfinalized : start.state.finalizedCheckpoint.epoch < w.activationEligibilityEpoch)
    -- Its activation epoch is finite at the end of the tail.
    (assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Some slot step in the tail crosses the eligibility epoch into finality.
    ∃ (before after : ForkedBeaconState preset) (_ : Run config checks start before)
      (_ : advanceSlotAcross config checks before = .ok after)
      (_ : Run config checks after now),
      before.state.finalizedCheckpoint.epoch < w.activationEligibilityEpoch ∧
        w.activationEligibilityEpoch ≤ after.state.finalizedCheckpoint.epoch :=
  (ActivationClock.core_results slots lookahead gen prefixRun electra tail found).2.2.1
    unfinalized assigned

/-- From Electra, unfinalized validators activate in eligibility order. -/
theorem Run.activationEpoch_le_of_eligibility_le
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {genesis start now : ForkedBeaconState preset}
    -- An epoch has at least two slots.
    (slots : 1 < preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead stays below `2^62`.
    (lookahead : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 62)
    -- The run starts from genesis.
    (gen : Genesis config checks genesis)
    -- The run reaches `start` from genesis.
    (prefixRun : Run config checks genesis start)
    -- The starting state is at Electra or later.
    (electra : .pectra ≤ start.fork)
    -- The run continues from `start` to `now`.
    (tail : Run config checks start now)
    {place other : ℕ} {w u : Validator}
    -- The first validator stands at `place` in the current registry.
    (foundW : now.state.validators.data[place]? = some w)
    -- The second validator stands at `other` in the current registry.
    (foundU : now.state.validators.data[other]? = some u)
    -- The first validator's eligibility was not yet finalized at the start of the tail.
    (unfinalized : start.state.finalizedCheckpoint.epoch < w.activationEligibilityEpoch)
    -- The first validator was eligible no later than the second.
    (eligibleLe : w.activationEligibilityEpoch ≤ u.activationEligibilityEpoch) :
    -- The first validator activates no later than the second.
    w.activationEpoch ≤ u.activationEpoch :=
  (ActivationClock.core_results slots lookahead gen prefixRun electra tail foundW).2.2.2.1
    unfinalized foundU eligibleLe

/-- From Electra, a funded unassigned validator becomes eligible next epoch. -/
theorem Run.activationEligibilityEpoch_of_unassigned
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {genesis start now : ForkedBeaconState preset}
    -- An epoch has at least two slots.
    (slots : 1 < preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead stays below `2^62`.
    (lookahead : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 62)
    -- The run starts from genesis.
    (gen : Genesis config checks genesis)
    -- The run reaches `start` from genesis.
    (prefixRun : Run config checks genesis start)
    -- The starting state is at Electra or later.
    (electra : .pectra ≤ start.fork)
    -- The run continues from `start` to `now`.
    (tail : Run config checks start now)
    {place : ℕ} {v w : Validator}
    -- The validator stands at `place` at the start of the tail.
    (foundStart : start.state.validators.data[place]? = some v)
    -- The validator stands at `place` at the end of the tail.
    (foundNow : now.state.validators.data[place]? = some w)
    -- At the start, it had no eligibility epoch.
    (unassigned : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    -- At the start, it met the minimum activation balance.
    (funded : preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance)
    -- The tail advances into a later epoch.
    (laterEpoch : (getCurrentEpoch start.state).toNat < (getCurrentEpoch now.state).toNat) :
    -- Its eligibility epoch is one past the starting epoch.
    w.activationEligibilityEpoch.toNat = (getCurrentEpoch start.state).toNat + 1 :=
  (ActivationClock.core_results slots lookahead gen prefixRun electra tail foundNow).2.2.2.2
    foundStart unassigned funded laterEpoch

end EthLib.Consensus
