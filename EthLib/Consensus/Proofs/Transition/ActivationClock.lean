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
open EthLib.Consensus renaming BeaconState → BS, Validator → V, FAR_FUTURE_EPOCH → FAR,
  getCurrentEpoch → ce, processRegistryUpdates → pR, EpochTrace → ET, mutatorEpochFrameLaws → mL,
  ForkedBeaconState → FS, frame_processBlock → fB, applySignedBlock_steps → aB,
  liftAccessor_ok → lA, increaseBalance_validators → iB, advanceSlotAcross → aS,
  processUpgrades_induction → pU
open EthLib.Base renaming bind_ok_iff → bk
open EthLib.Consensus.EpochStage renaming action_cases → aC
open UInt64 renaming le_iff_toNat_le → leN, lt_iff_toNat_lt → ltN, le_trans → leT, not_le → nle
open Array renaming getElem?_eq_some_iff → gS, getElem?_eq_getElem → gG

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {s t : BS preset fork} {a b c : Array V}

private abbrev el (w : V) := w.activationEligibilityEpoch
private abbrev fc (s : BS preset fork) := s.finalizedCheckpoint
private abbrev J (preset : Preset) (v : V) :=
  el v = FAR ∧ preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance
private abbrev ac (w : V) := w.activationEpoch

private theorem na {a b : Epoch} {p : Prop} (h : a ≤ b) (k : b < a) : p :=
  absurd h (UInt64.not_le.mpr k)

private theorem one {a : Array V} {i : ℕ} {v w : V}
    (h : a[i]? = some v) (k : a[i]? = some w) : v = w :=
  Option.some.inj (h.symm.trans k)

private theorem get {a b : Array V} {i : ℕ} {w : V} (z : b.size = a.size) (h : b[i]? = some w) :
    ∃ v, a[i]? = some v := ⟨_, gG (z ▸ (gS.mp h).1)⟩

private theorem no {p q : Prop} (h : p) (d : ¬p := by dsimp only; decide) : q := absurd h d

/-- Each record keeps both activation fields, or is new with neither set. -/
private def K (a b : Array V) : Prop := a.size ≤ b.size ∧ ∀ (i : ℕ) (w : V), b[i]? = some w →
  (∃ v, a[i]? = some v ∧ el w = el v ∧ ac w = ac v) ∨
  a.size ≤ i ∧ el w = FAR ∧ ac w = FAR

private theorem K.refl (a : Array V) : K a a := ⟨le_rfl, fun _ w h => .inl ⟨w, h, rfl, rfl⟩⟩

private theorem K.trans (x : K a b) (y : K b c) : K a c := by
  refine ⟨x.1.trans y.1, fun i w h => ?_⟩
  rcases y.2 i w h with ⟨v, hv, e, f⟩ | ⟨l, n⟩
  · exact e ▸ f ▸ x.2 i v hv
  · exact .inr ⟨x.1.trans l, n⟩

private theorem K.keep {p : Epoch → Prop} (k : K a b) (z : p FAR) {i : ℕ} {w : V}
    (h : b[i]? = some w)
    (f : ac w = FAR) (q : ∀ v, a[i]? = some v → ac v = FAR → p (el v)) : p (el w) := by
  rcases k.2 i w h with ⟨v, hv, a, b⟩ | ⟨-, a, -⟩
  · exact a ▸ q v hv (b ▸ f)
  · exact a ▸ z

private abbrev R (s t : BS preset fork) : Prop := K s.validators.data t.validators.data

private theorem rf (s : BS preset fork) : R s s := .refl _
private theorem tr {r s t : BS preset fork} (x : R r s) (y : R s t) : R r t := x.trans y

private theorem same (h : t.validators = s.validators := by rfl) : R s t := by
  rw [R, h]
  exact rf _

private theorem pv {n : ℕ} {v : V} {h} : (s.putValidator n h v).validators.data =
    s.validators.data.set n v h := by simp [BeaconState.putValidator]

private theorem put {n : ℕ} {o v : V} (f : getValidatorAt s n = .ok o)
    (ok : s.setValidatorAt n v = .ok t)
    (e : el v = el o := by rfl)
    (g : ac v = ac o := by rfl) : R s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  refine ⟨by simp [pv], fun i w h => .inl ?_⟩
  rw [pv, Array.getElem?_set] at h
  split at h
  · subst n
    cases h
    exact ⟨o, getValidatorAt_eq_ok_iff.mp f, e, g⟩
  · exact ⟨w, h, rfl, rfl⟩

private theorem put' {n : ValidatorIndex} {o v : V} (f : getValidator s n = .ok o)
    (ok : s.setValidator n v = .ok t)
    (e : el v = el o := by rfl)
    (g : ac v = ac o := by rfl) : R s t :=
  put (by rwa [← getValidator_eq_getValidatorAt]) (by rwa [← setValidator_eq_setValidatorAt]) e g

private theorem add {d : PendingDeposit}
    (ok : applyPendingDeposit config checks s d = .ok t) : R s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, r⟩ | ⟨_, r⟩
  exacts [rf _, same (iB r), push r]
where
  push {s t : BS preset fork} {p c a} (r : addValidatorToRegistry s p c a = .ok t) : R s t := by
    rw [R, addValidatorToRegistry_validators_eq_push r]
    refine ⟨by simp, fun i w h => ?_⟩
    rw [Array.getElem?_push] at h
    split at h
    · cases h
      exact .inr ⟨by omega, rfl, rfl⟩
    · exact .inl ⟨w, h, rfl, rfl⟩

private theorem exit {n : ValidatorIndex}
    (ok : initiateValidatorExit config s n = .ok t) : R s t := by
  obtain ⟨v, f, ⟨_, rfl⟩ | ⟨_, q, _, _, qu, _, w⟩⟩ := initiateValidatorExit_ok ok
  · exact rf _
  · obtain ⟨_, _, eq⟩ := exitEpochAndUpdateChurnAtFork_eq qu
    have h : q.validators = s.validators := congrArg (·.validators) eq
    exact (same h).trans (put' ((getValidator_of_validators_eq h n).trans f) w)

private theorem slash {n : ValidatorIndex} {o}
    (ok : slashValidator config s n o = .ok t) : R s t := by
  obtain ⟨r, rfl⟩ := slashValidator_ok ok
  refine (exit r.exitedOk).trans <| (put' r.validatorOk r.markedOk).trans (same ?_)
  rw [r.validators_result, iB r.whistleblowerPaidOk,
    iB r.raisedOk, decreaseBalance_validators r.loweredOk]

private theorem deposit {d : Deposit}
    (ok : processDeposit config checks s d = .ok t) : R s t := by
  obtain ⟨_, _, n, _, ap⟩ := processDeposit_ok ok
  refine (same (t := { s with eth1DepositIndex := n })).trans ?_
  rcases applyDeposit_cases ap with rfl | ⟨_, m, _, rfl | ⟨-, ad⟩, -, rfl⟩ | ⟨_, ad⟩
  exacts [rf _, same, (add.push ad).trans (same (s := m)), add ad]

private theorem request {e : .pectra ≤ fork} {r : DepositRequest}
    (ok : processDepositRequest s e r = .ok t) : R s t := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  exact same

private theorem withdrawal {e : .pectra ≤ fork} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest config s e r = .ok t) : R s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, x⟩ | ⟨_, _, _, _, x⟩
  · exact rf _
  · exact exit x
  simp only [requestPartialWithdrawal, bk, lA, pure, Except.pure] at x
  obtain ⟨_, _, _, _, x⟩ := x
  split at x
  · simp only [bk, lA, Except.ok.injEq] at x
    obtain ⟨_, h, _, _, _, _, rfl⟩ := x
    exact same (computeExitEpochAndUpdateChurn_earliest h).2.1
  · cases x
    exact rf _

private theorem consolidation {e : .pectra ≤ fork} {r : ConsolidationRequest}
    (ok : processConsolidationRequest config s e r = .ok t) : R s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, x⟩ | ⟨_, _, _, _, ac, x⟩
  · exact rf _
  · obtain ⟨r, rfl⟩ := switchToCompoundingValidator_steps x
    exact (put' r.validatorOk r.switchedOk).trans
      (same (congrArg (·.validators) (queueExcessActiveBalance_writes r.queuedOk).choose_spec))
  · obtain ⟨r, rfl⟩ := queueConsolidation_steps x
    exact (same (t := r.churn.result.1)).trans
      ((put' (s := r.churn.result.1) (getValidator_eq_ok_iff.mpr ac.sourceAt)
        r.writtenOk).trans same)

/-- A block changes neither activation field of a validator, and a new one has neither set. -/
private theorem block {engine : ExecutionEngine preset fork}
    {b : BeaconBlock preset fork} (ok : processBlock config checks engine s b = .ok t) :
    R s t := by
  let laws : BlockOperationLaws config checks (R (preset := preset) (fork := fork)) :=
    { refl := rf
      trans := tr
      proposerSlashing := fun h => slash (slashValidator_of_processProposerSlashing h)
      attesterSlashing := fun h => foldlM_slashIfSlashable_rel R rf tr
        (fun _ _ => slash) (foldlM_slashIfSlashable_of_processAttesterSlashing h)
      attestation := fun h => same (processAttestation_registry h).1
      deposit := deposit
      initiateValidatorExit := exit
      setValidatorAt := fun f h _ e => put f h (by rw [e]) (by rw [e])
      executionRequests :=
        processExecutionRequests_step_of R rf tr request withdrawal consolidation }
  exact laws.processBlock (fun st => st.step_of R rf tr
    (fun _ => processParentExecutionPayload_step_of R rf tr (fun _ h => same h) withdrawal
      consolidation)
    (fun h => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq h; exact same)
    (fun _ h => same (processBlockExecution_validators h))
    (fun h => by obtain ⟨_, rfl⟩ := processRandao_eq h; exact same)
    (fun h => by obtain ⟨_, _, r⟩ := processEth1Data_eq h; exact r ▸ same))
    (fun h => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq h; exact same) ok

/-- A stage of an epoch other than the registry updates does neither. -/
private theorem stage {k : EpochStage} (a : k ≠ .registry) (ok : action config checks k s = .ok t) :
    R s t := by
  have e := aC.mp ok
  cases k
  case registry => exact absurd rfl a
  case pendingDeposits =>
    simp only [EpochStage.Edge] at e
    split at e
    · exact processPendingDeposits_of R rf tr add (fun _ _ _ => same) e
    · cases e
      exact rf _
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (R s) (fun _ _ _ x ok => x.trans ?_) (.refl _) e
    simp only [updateEffectiveBalance, bk, lA] at ok
    obtain ⟨_, f, _, _, _, _, w⟩ := ok
    exact put f w
  all_goals exact same (e.validators_eq ⟨nofun, nofun, nofun⟩)

/-- The stages after justification keep the finalized checkpoint. -/
private theorem fin {l : List EpochStage} (o : ∀ k ∈ l, k ≠ .justification)
    (tc : ET (action config checks) l s t) :
    fc t = fc s := by
  refine tc.transport (fun (s t : BS preset fork) => fc t = fc s)
    (fun _ => rfl) (fun x y => y.trans x) fun k m s t ok => ?_
  have e := aC.mp ok
  by_cases p : k = .pendingDeposits ∨ k = .payments ∨ k = .participation
  · rcases p with rfl | rfl | rfl <;> simp only [EpochStage.Edge] at e <;> split at e
    · exact (frame_processPendingDeposits e).finalized
    · exact e ▸ rfl
    · exact (frame_processBuilderPendingPayments e).finalized
    · exact e ▸ rfl
    · subst e; exact (frame_processParticipationFlagUpdates _ _).finalized
    · exact (frame_processParticipationRecordUpdates e).finalized
  · simp only [not_or] at p
    exact (mL.toEpochStepLaws.epochEdge ⟨o k m, p.2.1, p.2.2, p.1⟩ ok).finalized

/-- A slot inside an epoch keeps the registry, and an epoch-ending slot runs registry updates. -/
private theorem slot (ok : advanceSlot config checks s = .ok t) (inv : Invariant s) :
    t.validators = s.validators ∧ fc t = fc s ∧ ce t = ce s ∨
    ∃ b a : BS preset fork, b.validators = s.validators ∧
      ce b = ce s ∧ pR config b = .ok a ∧ R a t ∧ fc t = fc b ∧ (fc b).epoch ≤ ce s ∧
      (ce t).toNat = (ce s).toNat + 1 := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, eq⟩ := processSlot_ok run.cachedOk
  have ep := getCurrentEpoch_toNat run.result
  change _ = run.next.toNat / _ at ep
  rw [run.next_toNat, Nat.succ_div, ← run.next_toNat, ← getCurrentEpoch_toNat] at ep
  have dv : preset.SLOTS_PER_EPOCH.toNat ∣ run.next.toNat ↔
      run.next % preset.SLOTS_PER_EPOCH = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, Nat.dvd_iff_mod_eq_zero]
    rfl
  simp only [dv] at ep
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨z, eO⟩ | ⟨z, eO⟩
  · rw [ite_eq_left z] at ep
    have tc := processEpoch_trace eO
    rw [epochStages_eq_cut .registry] at tc
    obtain ⟨b, a, pre, reg, post⟩ := ET.cut.mp tc
    have inv := (frame_processSlot run.cachedOk).invariant inv
    change ET _ (.justification :: [.inactivity, .rewards]) _ _ at pre
    obtain _ | ⟨j, pre⟩ := pre
    obtain ⟨⟨o1, o2⟩, -, o3, sl, va, -⟩ :=
      processJustificationAndFinalization_invariant inv.ordered inv.settled (aC.mp j)
    have o : ∀ k ∈ [EpochStage.inactivity, .rewards],
        (k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧ k ≠ .pendingDeposits) ∧
        k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances := by decide
    have w := pre.transport MutatorFrame (fun _ => mL.refl _)
      mL.trans fun k m _ _ ok => mL.epochEdge (o k m).1 ok
    have v := pre.transport (fun (s t : BS preset fork) => t.validators = s.validators)
      (fun _ => rfl) (fun x y => y.trans x) fun k m _ _ ok => (aC.mp ok).validators_eq (o k m).2
    have cs : ce run.cached = ce s := by rw [eq]; rfl
    refine .inr ⟨b, a, by rw [v, va, eq], ?_, aC.mp reg, ?_,
      fin (t := run.epoched) (l := .registry :: stagesAfter .registry) (by decide)
        (.cons reg post), ?_, ep⟩
    · rw [← cs, ce, w.slot, sl]
      rfl
    · exact show R a run.epoched from
        post.transport R rf tr fun k m _ _ ok => stage (by rintro rfl; revert m; decide) ok
    · rw [fc, w.finalized, ← cs]
      exact leT o1 (leT o2 o3)
  · rw [ite_eq_right z, Nat.add_zero] at ep
    exact .inl ⟨by rw [AdvanceSlotRun.result, eO, eq], by rw [AdvanceSlotRun.result, eO, eq],
      UInt64.toNat_inj.mp ep⟩

variable {x y z : FS preset}

private abbrev vs (x : FS preset) : Array V := x.state.validators.data
private abbrev ep (x : FS preset) : ℕ := (ce x.state).toNat
private abbrev fn (x : FS preset) : Epoch := (fc x.state).epoch
private abbrev la (preset : Preset) : ℕ := preset.MAX_SEED_LOOKAHEAD.toNat

/-- The registry updates and later stages of the epoch `e`, which leave the finalized epoch `f`. -/
private def T (preset : Preset) (e : ℕ) (f : Epoch) (a b : Array V) : Prop :=
  a.size ≤ b.size ∧ ∀ (i : ℕ) (w : V), b[i]? = some w →
  (ac w = FAR → f < el w) ∧
  ((∃ v, a[i]? = some v ∧ (el w = el v ∧ ac w = ac v ∧ ¬J preset v ∨ el v = FAR ∧ ac w = ac v ∧
        (el w).toNat = e + 1 ∨
      el w = el v ∧ ac v = FAR ∧ (ac w).toNat = e + 1 + la preset ∧ el w ≤ f)) ∨
  a.size ≤ i ∧ el w = FAR ∧ ac w = FAR)

/-- From Electra the registry updates activate every validator whose eligibility is finalized. -/
private theorem electra (e : .pectra ≤ fork) (ok : pR config s = .ok t) (f : (fc s).epoch ≤ ce s)
    (g : (ce s).toNat + 1 + la preset < 2 ^ 64 - 1) :
    T preset (ce s).toNat (fc s).epoch s.validators.data t.validators.data := by
  obtain ⟨A, aO, h⟩ := processRegistryUpdates_cases_of_electra e ok
  have av := (computeActivationExitEpoch_ok_iff.mp aO).2
  have sz := (sameSizes_processRegistryUpdates ok).1
  refine ⟨sz.ge, fun i w hw => ?_⟩
  obtain ⟨v, hv⟩ := get sz hw
  obtain ⟨w', hw', o⟩ := h i v hv
  obtain rfl := one hw hw'
  have q (h : isEligibleForActivationQueue preset fork v = false) : ¬J preset v := by
    simpa [isEligibleForActivationQueue, e] using h
  have act := @Internal.assigned_of_active v (ce s)
  rcases o with ⟨a, n, nO, rfl⟩ | ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, x, y, rfl, -⟩ |
    ⟨a, -, c, rfl⟩ | ⟨a, -, c, rfl⟩
  · have nv := (addChecked_ok_iff.mp nO).2
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at a
    exact ⟨fun _ => ltN.mpr (nv.symm ▸ Nat.lt_succ_of_le (leN.mp f) : _ < n.toNat),
      .inl ⟨v, hv, .inr (.inl ⟨a.1, rfl, nv⟩)⟩⟩
  iterate 2 · exact ⟨fun z => absurd z (act b), .inl ⟨_, hv, .inl ⟨rfl, rfl, q a⟩⟩⟩
  · simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    exact ⟨fun z => absurd ((congrArg (·.toNat) z).symm.trans av) (Nat.ne_of_gt g),
      .inl ⟨v, hv, .inr (.inr ⟨rfl, c.2, av, c.1⟩)⟩⟩
  · refine ⟨fun z => ?_, .inl ⟨_, hv, .inl ⟨rfl, rfl, q a⟩⟩⟩
    simpa [isEligibleForActivation, z] using c

private theorem next {g k : Fork} (h : (config.nextConsensusFork g).map Prod.fst = some k) :
    g < .pectra → .pectra ≤ k → g = .dencun := by
  cases g <;> cases h <;> (dsimp only; decide)

/-- From Electra an upgrade changes neither activation field. -/
private theorem upgrade {z : {z : FS preset // x.fork < z.fork}} (e : .pectra ≤ x.fork)
    (ok : upgradeNext config checks x = .ok z) : K (vs x) (vs z.val) := by
  rw [vs, vs, upgradeNext_validators_of_electra e ok]
  exact K.refl _

/-- The upgrade to Electra empties the activation queue. -/
private theorem enter {z : {z : FS preset // x.fork < z.fork}} (e : x.fork < .pectra)
    (ok : upgradeNext config checks x = .ok z) (l : .pectra ≤ z.val.fork) {i : ℕ} {w : V}
    (h : (vs z.val)[i]? = some w) (f : ac w = FAR) : el w = FAR := by
  obtain ⟨g, s⟩ := x
  obtain rfl : g = .dencun := next (upgradeNext_fork ok) e l
  obtain ⟨u, uO, ⟨⟩⟩ := bk.mp ok
  simp only [upgradeToElectra, bk] at uO
  obtain ⟨_, -, _, -, _, -, _, -, m, a, b⟩ := uO
  have go {l : List ValidatorIndex} {t u : BS preset .pectra}
      (p : ∀ (i : ℕ) (w : V), t.validators.data[i]? = some w → ac w = FAR →
        el w = FAR ∨ i.toUInt64 ∈ l)
      (h : l.foldlM (fun s i => queuePreActivation s (by decide) i) t = .ok u) :
      ∀ (i : ℕ) (w : V), u.validators.data[i]? = some w → ac w = FAR → el w = FAR := by
    induction l generalizing t with
    | nil => cases h; simpa using p
    | cons n l ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨q, o, h⟩ := bk.mp h
      refine ih (fun i w h z => ?_) h
      simp only [queuePreActivation, bk, lA, pure, Except.pure, Except.ok.injEq] at o
      obtain ⟨v, f, _, -, _, -, _, s1, _, s2, rfl⟩ := o
      obtain ⟨_, rfl⟩ := setBalance_ok s1
      obtain ⟨il, rfl⟩ := setValidator_ok s2
      have ib := (gS.mp h).1
      rw [pv] at h ib
      simp only [Array.getElem?_set, Array.size_set] at h ib
      split at h
      · cases h
        exact .inl rfl
      · rename_i ne
        refine (p i w h z).imp_right fun h => (List.mem_cons.mp h).resolve_left fun h => ne ?_
        rw [← h, toNat_toUInt64
          (ib.trans_le ((t.validators.size_le (by decide)).trans (UInt64.toNat_lt _).le))]
  have c : R m u := foldlM_ok_rel R rf tr (fun _ _ _ o => by
      rcases queueCompoundingExcess_cases o with rfl | ⟨_, -, -, o⟩
      · exact rf _
      · exact same (congrArg (·.validators) (queueExcessActiveBalance_writes o).choose_spec)) b
  refine c.keep (p := (· = FAR)) rfl h f (go (fun i w h z => .inr ?_) a i)
  simp only [preActivationIndices, List.mem_map, List.mem_mergeSort, List.mem_filter]
  exact ⟨(w, i), ⟨List.mem_zipIdx_iff_getElem?.mpr (by simpa using h), by simpa using z⟩, rfl⟩

private theorem iv (gen : Genesis config checks x) (r : Run config checks x y) :
    Invariant y.state :=
  r.invariant gen.invariant

private theorem up (e : .pectra ≤ x.fork) (r : Run config checks x y) : .pectra ≤ y.fork := by
  induction r with
  | nil => exact e
  | snoc _ st ih => exact Nat.le_trans ih st.chainStep.fork_le

/-- Finality passes an epoch in one slot of the run. -/
private theorem cross {q : Epoch} (tail : Run config checks x y) (a : fn x < q) (b : q ≤ fn y) :
    ∃ (m n : FS preset) (_ : Run config checks x m)
      (_ : aS config checks m = .ok n) (_ : Run config checks n y),
      fn m < q ∧ q ≤ fn n := by
  induction tail with
  | nil => exact na b a
  | @snoc m y pre st ih =>
    by_cases c : q ≤ fn m
    · obtain ⟨m', n, r, ok, r', d⟩ := ih c
      exact ⟨m', n, r, ok, r'.snoc st, d⟩
    rcases st with ok | ⟨_, _, _, ok⟩
    · exact ⟨m, y, pre, ok, .nil, nle.mp c, b⟩
    · obtain ⟨br, rfl⟩ := aB ok
      rw [show fn _ = _ from congrArg (·.epoch) (fB br.processedOk).finalized] at b
      exact absurd b c

private theorem fin_le (inv : Invariant x.state) : (fn x).toNat ≤ ep x :=
  leN.mp <| leT inv.ordered.1 <| leT inv.ordered.2 <| leT inv.settled (getPreviousEpoch_le _)

section
variable (h : 1 < preset.SLOTS_PER_EPOCH.toNat ∧ preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 62)
  (gen : Genesis config checks z)
include h

private theorem room (s : BS preset fork) : (ce s).toNat + 1 + la preset < 2 ^ 64 - 1 := by
  have a := getCurrentEpoch_toNat s
  have b := Nat.div_le_div_left (c := 2) (a := s.slot.toNat) h.1 (by decide)
  have := s.slot.toNat_lt
  have := h.2
  dsimp [la]
  omega

private theorem fn_lt (inv : Invariant x.state) : fn x < FAR := ltN.mpr <| by
    have := fin_le inv
    have : ep x + 1 + _ < _ := room h x.state
    change _ < 2 ^ 64 - 1
    omega

private theorem step (e : .pectra ≤ x.fork) (inv : Invariant x.state)
    (iy : Invariant y.state) (st : Step config checks x y) :
    K (vs x) (vs y) ∧ ep y = ep x ∧ fn y = fn x ∨
    T preset (ep x) (fn y) (vs x) (vs y) ∧ ep y = ep x + 1 ∧ (fn y).toNat ≤ ep x := by
  rcases st with ok | ⟨_, _, _, ok⟩
  swap
  · obtain ⟨br, rfl⟩ := aB ok
    have f := fB br.processedOk
    exact .inl ⟨block br.processedOk, by simp only [ep, ce, f.slot], congrArg (·.epoch) f.finalized⟩
  obtain ⟨g, s⟩ := x
  obtain ⟨t, sO, uO⟩ := bk.mp ok
  change processUpgrades config checks ⟨g, t⟩ = _ at uO
  have u1 : ep y = (ce t).toNat := by rw [ep, ce, processUpgrades_slot uO]; rfl
  have u2 : fn y = (fc t).epoch := congrArg (·.epoch) (processUpgrades_finalized uO)
  have k : K t.validators.data (vs y) := (pU
    (property := fun z => .pectra ≤ z.fork ∧ K t.validators.data (vs z)) (fun {p q} w ok =>
      ⟨Nat.le_trans w.1 q.property.le, w.2.trans (upgrade w.1 ok)⟩)
    (forked := ⟨g, t⟩) ⟨e, .refl _⟩ uO).2
  have lt := fn_lt h iy
  rcases slot sO inv with ⟨v, f, p⟩ | ⟨b, a, v, p, reg, r, f, le, q⟩
  · exact .inl ⟨by rwa [v] at k, u1.trans (congrArg (·.toNat) p), u2.trans (congrArg (·.epoch) f)⟩
  · have w := electra e reg (by rwa [p]) (room h b)
    rw [p, v, ← f, ← u2] at w
    have k := r.trans k
    refine .inr ⟨⟨w.1.trans k.1, fun i c h => ?_⟩, u1.trans q, by rw [u2, f]; exact leN.mp le⟩
    rcases k.2 i c h with ⟨v, hv, p, q⟩ | ⟨l, p, q⟩
    · exact p ▸ q ▸ w.2 i v hv
    · exact ⟨fun _ => p ▸ lt, .inr ⟨w.1.trans l, p, q⟩⟩

include gen in
/-- From Electra a validator with no activation epoch has an eligibility that is not finalized. -/
private theorem base (r : Run config checks z y) (e : .pectra ≤ y.fork) {i : ℕ} {w : V}
    (hw : (vs y)[i]? = some w) (f : ac w = FAR) :
    fn y < el w := by
  induction r generalizing i w with
  | nil =>
    rw [gen.phase0] at e
    exact absurd e (by decide)
  | @snoc x z pre st ih =>
    have inv := iv gen pre
    have iz := iv gen (pre.snoc st)
    by_cases l : .pectra ≤ x.fork
    · rcases step h l inv iz st with ⟨k, -, q⟩ | ⟨k, -⟩
      · exact k.keep (fn_lt h iz) hw f fun _ hv f => q ▸ ih l hv f
      · exact (k.2 i w hw).1 f
    rcases st with ok | ⟨_, _, _, ok⟩
    swap
    · exact absurd e l
    obtain ⟨g, s⟩ := x
    obtain ⟨t, sO, uO⟩ := bk.mp ok
    change processUpgrades config checks ⟨g, t⟩ = _ at uO
    rw [pU (property := fun z => .pectra ≤ z.fork → ∀ (i : ℕ) (w : V), (vs z)[i]? = some w →
        ac w = FAR → el w = FAR)
      (fun {p q} w ok l i w' hw f => by
        by_cases n : .pectra ≤ p.fork
        · exact (upgrade n ok).keep (p := (· = FAR)) rfl hw f (w n i)
        · exact enter (Nat.lt_of_not_le n) ok l hw f)
      (forked := ⟨g, t⟩) (fun e => absurd e l) uO e i w hw f]
    exact fn_lt h iz

variable (r : Run config checks z x) (e : .pectra ≤ x.fork) (tail : Run config checks x y)
include gen r e tail

/-- A record whose eligibility was finalized at `x` was there with the same two fields. -/
private theorem link : ep x ≤ ep y ∧ ∀ {i : ℕ} {w : V}, (vs y)[i]? = some w → el w ≤ fn x →
      ∃ v, (vs x)[i]? = some v ∧ el w = el v ∧ ac w = ac v := by
  have inv := iv gen r
  have new {w : V} {p : Prop} (a : el w = FAR) (b : el w ≤ fn x) : p := na (a ▸ b) (fn_lt h inv)
  induction tail with
  | nil => exact ⟨le_rfl, fun hw _ => ⟨_, hw, rfl, rfl⟩⟩
  | @snoc m y pre st ih =>
    rcases step h (up e pre) (iv gen (r.append pre)) (iv gen ((r.append pre).snoc st)) st with
      ⟨k, p, -⟩ | ⟨k, p, -⟩
    · refine ⟨p ▸ ih.1, fun {i w} hw f => ?_⟩
      rcases k.2 i w hw with ⟨v, hv, a, b⟩ | ⟨-, a, -⟩
      · exact a ▸ b ▸ ih.2 hv (a ▸ f)
      · exact new a f
    · refine ⟨p ▸ Nat.le_succ_of_le ih.1, fun {i w} hw f => ?_⟩
      rcases (k.2 i w hw).2 with ⟨v, hv, ⟨a, b, -⟩ | ⟨-, -, c⟩ | ⟨a, b, -⟩⟩ | ⟨-, a, -⟩
      · exact a ▸ b ▸ ih.2 hv (a ▸ f)
      · exact absurd ((c ▸ leN.mp f).trans (fin_le inv)) (Nat.not_le.mpr (Nat.lt_succ_of_le ih.1))
      · obtain ⟨u, hu, c, d⟩ := ih.2 hv (a ▸ f)
        exact na (c ▸ a ▸ f) (base h gen r e hu (d ▸ b))
      · exact new a f

/-- A validator that can join the queue does so at the end of the epoch. -/
private theorem join {i : ℕ} {v w : V} (hv : (vs x)[i]? = some v) (hw : (vs y)[i]? = some w)
    (a : el v = FAR) (b : preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance) :
    if ep y = ep x then el w = FAR else (el w).toNat = ep x + 1 := by
  have il := (gS.mp hv).1
  induction tail generalizing w with
  | nil =>
    simpa [← one hv hw] using a
  | @snoc m y pre st ih =>
    have im : i < m.state.validators.data.size := by
      have sz : ∀ {a b : FS preset}, Run config checks a b → .pectra ≤ a.fork →
          Run config checks z a → a.state.validators.data.size ≤ b.state.validators.data.size := by
        intro a b rab ea rga
        induction rab with
        | nil => exact le_rfl
        | snoc pre' st' ih' =>
          have hst := step h (up ea pre') (iv gen (rga.append pre'))
            (iv gen ((rga.append pre').snoc st')) st'
          rcases hst with ⟨k', -, -⟩ | ⟨k', -, -⟩
          · exact ih'.trans k'.1
          · exact ih'.trans k'.1
      exact il.trans_le (sz pre e r)
    have hm := gG im
    have ih := ih hm
    have le := (link h gen r e pre).1
    have iy := iv gen ((r.append pre).snoc st)
    rcases step h (up e pre) (iv gen (r.append pre)) iy st with ⟨k, p, -⟩ | ⟨k, p, -⟩
    · rcases k.2 i w hw with ⟨u, hu, c, -⟩ | ⟨l, -⟩
      · obtain rfl := one hm hu
        rwa [c, p]
      · exact absurd im (Nat.not_lt_of_le l)
    rw [ite_eq_right (by omega)]
    rcases (k.2 i w hw).2 with ⟨u, hu, o⟩ | ⟨l, -⟩
    swap
    · exact absurd im (Nat.not_lt_of_le l)
    obtain rfl := one hm hu
    by_cases s : ep m = ep x
    · rw [ite_eq_left s] at ih
      have ef := pre.effectiveKept_of_same_epoch (UInt64.toNat_inj.mp s) i il
      simp only [effectiveAt, show m.state.validators.data[i]? = _ from hm,
        show x.state.validators.data[i]? = _ from hv] at ef
      have ef : _ = v.effectiveBalance := UInt64.toNat_inj.mp ef
      rcases o with ⟨-, -, c⟩ | ⟨-, -, c⟩ | ⟨c, -, -, d⟩
      · exact absurd ⟨ih, ef ▸ b⟩ c
      · exact c.trans (by rw [s])
      · rw [c, ih] at d
        exact na d (fn_lt h iy)
    · rw [ite_eq_right s] at ih
      rcases o with ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩
      · rwa [c]
      · rw [c] at ih
        exact absurd ih (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (room h x.state)))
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
  have two {m n : FS preset} (p : Run config checks start m)
      (ok : aS config checks m = .ok n) (q : Run config checks n now) {i : ℕ} {w : V}
      (hw : (vs now)[i]? = some w) (a : fn m < el w) (b : el w ≤ fn n) :
      ep n = ep m + 1 ∧ (ac w).toNat = ep n + la preset := by
    have s := Step.slot ok
    have rm := r.append p
    have rn := rm.snoc s
    have en := up e (p.snoc s)
    obtain ⟨v, hv, c, d⟩ := (link h gen rn en q).2 hw b
    rw [c] at a b
    rw [d]
    have ir := iv gen rn
    rcases step h (up e p) (iv gen rm) ir s with ⟨-, -, f⟩ | ⟨k, p, l⟩
    · exact na (f ▸ b) a
    refine ⟨p, ?_⟩
    have b' := leN.mp b
    rcases (k.2 i v hv).2 with ⟨u, hu, ⟨x, y, -⟩ | ⟨-, -, x⟩ | ⟨-, -, x, -⟩⟩ | ⟨-, x, -⟩
    · by_cases z : ac u = FAR
      · exact na b ((k.2 i v hv).1 (y.trans z))
      · exact na (x ▸ rm.eligibility_le_finalized gen i u hu z) a
    · omega
    · exact p.symm ▸ x
    · exact na (x ▸ b) (fn_lt h ir)
  have run := r.append tail
  have en := up e tail
  have fz {i : ℕ} {w : V} (hw : (vs now)[i]? = some w) : ac w ≠ FAR ↔ el w ≤ fn now :=
    ⟨run.eligibility_le_finalized gen i w hw, fun a b => na a (base h gen run en hw b)⟩
  refine ⟨fz hw, fun p ok q => two p ok q hw, fun a b => cross tail a ((fz hw).mp b),
    fun a {j u} hu b => ?_, fun {v} hv a b c => ?_⟩
  · by_cases z : ac u = FAR
    · exact leN.mpr (show _ ≤ (ac u).toNat from z ▸ Nat.le_of_lt_succ (ac w).toNat_lt)
    obtain ⟨m, n, p, ok, q, c, d⟩ := cross tail (UInt64.lt_of_lt_of_le a b) ((fz hu).mp z)
    have p' := p.snoc (.slot ok)
    obtain ⟨m', n', o, ok', o', c', d'⟩ := cross p' a (leT b d)
    have k := (link h gen (r.append (o.snoc (.slot ok'))) (up e (o.snoc (.slot ok'))) o').1
    refine leN.mpr ?_
    change (ac w).toNat ≤ (ac u).toNat
    rw [(two o ok' (o'.append q) hw c' d').2, (two p ok q hu c d).2]
    omega
  · exact (ite_eq_right (Nat.ne_of_gt c)).mp (join h gen r e tail hv hw a b)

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
