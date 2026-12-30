module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsPq
public import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
public import EthLib.Consensus.Proofs.Transition.BuilderDebtGrowth
import EthLib.Base.Proofs.List
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.RegistryWrites

/-!
# Exited builder payout deadline

From Gloas through PQ, an exited builder with stake is paid out once enough full parents arrive.

Queued bid payments go first in every payload, so the bound counts open payments and paid bids.
-/

namespace EthLib.Consensus

namespace BuilderExit

open EthLib.Base

section
variable {p : Preset} {f : Fork} {c : Config} {K : SignatureChecks} {s t : BeaconState p f}
  {g : .glamsterdam ≤ f}

/-- The next sweep of builders starts where it did. -/
def Still (s t : BeaconState p f) : Prop :=
  t.nextWithdrawalBuilderIndex = s.nextWithdrawalBuilderIndex

private theorem Still.of_writes (h : WritesRegistry s t) : Still s t := h.keeps fun _ _ => rfl

private theorem stillLaws : EpochFrameLaws (@Still p f) where
  refl _ := rfl
  trans one two := two.trans one
  setValidatorAt set _ _ _ _ _ := .of_writes (writesRegistry_setValidatorAt set)
  increaseBalance computed := .of_writes (writesRegistry_increaseBalance computed)
  decreaseBalance computed := .of_writes (writesRegistry_decreaseBalance computed)
  initiateValidatorExit computed := .of_writes (writesRegistry_initiateValidatorExit computed)
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  aggregationWindow _ _ := rfl
  addValidatorToRegistry added _ := .of_writes (writesRegistry_addValidatorToRegistry added)
  pendingDeposits _ _ _ := rfl

private theorem still_operations {b : BeaconBlockBody p f} {l : Slot}
    (ok : processOperations c K s b l = .ok t) : Still s t := by
  have laws := stillLaws (p := p) (f := f)
  obtain ⟨_, _, _, proposersOk, attestersOk, attestedOk, rest⟩ :=
    processOperations_folds_of Still laws.refl (fun one two => laws.trans one two)
      (fun ok => .of_writes (writesRegistry_processDeposit ok))
      (fun ok => laws.processVoluntaryExit ok) (fun ok => laws.processBlsToExecutionChange ok)
      (fun ok => .of_writes (writesRegistry_processExecutionRequests ok)) ok
  have proposers := laws.foldlM (fun _ _ _ ok =>
    .of_writes (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
    proposersOk
  have attesters := laws.foldlM (fun s _ _ ok => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
    exact foldlM_ok_invariant (fun step => Still s step.1)
      (fun step _ _ before stepOk => by
        obtain ⟨_, slashedAny⟩ := step
        obtain ⟨run, rfl⟩ := slashIfSlashable_steps stepOk
        exact laws.trans before (run.result_of slashedAny (laws.refl _) fun _ _ slashed =>
          .of_writes (writesRegistry_slashValidator slashed)))
      (show Still s (s, false).1 from laws.refl s) folded) attestersOk
  have attested := laws.foldlM (fun s attestation _ ok => by
    by_cases altair : Fork.altair ≤ f
    · rw [processAttestation_of_altair altair] at ok
      obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
      have last : Still run.raised run.result := by
        rw [run.result_writes]
        rfl
      have flags : ∀ (current : Bool) (participation : EpochParticipation p f),
          Still s (setEpochParticipation s current participation) := by
        intro current participation
        rw [setEpochParticipation_eq]
        rfl
      exact laws.trans (flags _ _) (laws.trans (laws.increaseBalance run.raisedOk) last)
    obtain ⟨_, _, _, _, _, recorded, _⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept := recordPendingAttestation_ok recorded
    split at kept <;>
    · obtain ⟨_, rest⟩ := kept
      rw [← rest]
      rfl) attestedOk
  exact laws.trans proposers (laws.trans attesters (laws.trans attested rest))

private theorem still_parent {b : BeaconBlockBody p f}
    (ok : processParentExecutionPayload c K s g b = .ok t) : Still s t := by
  have laws := stillLaws (p := p) (f := f)
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, s1, _, _, s2, s3, s4, _, _, s5, _, o1, od, ow, oc, ob, ox, -, ov, -, rfl⟩
  · exact laws.refl _
  have h1 : Still s s1 := by rw [settleParentPayment_eq o1]; rfl
  have h2 := laws.trans (laws.foldlM (fun _ _ _ ok =>
      .of_writes (writesRegistry_processDepositRequest ok)) od)
    (laws.trans (laws.foldlM (fun _ _ _ ok =>
      .of_writes (writesRegistry_processWithdrawalRequest ok)) ow)
    (laws.foldlM (fun _ _ _ ok =>
      .of_writes (writesRegistry_processConsolidationRequest ok)) oc))
  have h3 : Still s2 s3 := laws.foldlM (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    rfl) ob
  have h4 : Still s3 s4 := laws.foldlM (fun _ _ _ ok => by
    rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, exited⟩
    · exact laws.refl _
    · simp only [initiateBuilderExit, bind_ok_iff] at exited
      obtain ⟨_, _, _, _, set⟩ := exited
      obtain ⟨_, rfl⟩ := setBuilder_ok set
      rfl) ox
  have h5 := processParentVoluntaryExits_rel Still laws.refl (fun one two => laws.trans one two)
    (fun ok => .of_writes (writesRegistry_processVoluntaryExitRequest ok)) ov
  exact laws.trans h1 (laws.trans h2 (laws.trans h3 (laws.trans h4 h5)))

/-- Only the withdrawals of a block move the start of the sweep of builders. -/
private theorem still_block {E : ExecutionEngine p f} {B : BeaconBlock p f}
    (ok : processBlock c K E s B = .ok t) :
    ∃ u v w, ∃ payload, processParentExecutionPayload c K s g B.body = .ok u ∧
      processBlockHeader u B = .ok v ∧
      processWithdrawals v (Nat.le_trans (by decide) g) payload = .ok w ∧
      Still s v ∧ Still w t := by
  have laws := stillLaws (p := p) (f := f)
  obtain ⟨u, v, w, d, r, e, o, y, uo, vo, wo, bo, ro, eo, es, oo, so⟩ := processBlock_gloas_ok g ok
  refine ⟨u, v, w, y, uo, vo, wo, laws.trans (still_parent uo) ?_, ?_⟩
  · obtain ⟨_, _, rfl⟩ := processBlockHeader_eq vo
    rfl
  have h1 : Still w d := by
    obtain ⟨_, a, ao, rfl⟩ := processExecutionPayloadBid_ok bo
    by_cases paid : 0 < (B.body.signedExecutionPayloadBid g).message.value
    · obtain ⟨_, _, _, _, rfl⟩ := recordBidPayment_of_pos paid ao
      rfl
    · simp only [recordBidPayment, paid, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ao
      subst ao
      rfl
  have h2 : Still d r := by
    obtain ⟨_, rfl⟩ := processRandao_eq ro
    rfl
  have h3 : Still r e := by
    by_cases before : f < .hegota
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq (eo before)
      rw [← rest]
      rfl
    · rw [es (Nat.le_of_not_lt before)]
      exact laws.refl _
  have h4 : Still o t := by
    split at so
    · exact laws.processSyncAggregate so
    · cases so
      exact laws.refl _
  exact laws.trans h1 (laws.trans h2 (laws.trans h3 (laws.trans (still_operations oo) h4)))

private theorem still_slot (altair : .altair ≤ f) (ok : advanceSlot c K s = .ok t) : Still s t := by
  have laws := stillLaws (p := p) (f := f)
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have h1 : Still s run.cached := by
    obtain ⟨_, e⟩ := processSlot_ok run.cachedOk
    rw [e]
    rfl
  refine laws.trans h1 ?_
  change Still run.cached run.epoched
  obtain ⟨-, eo⟩ | ⟨-, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [processEpoch_of_altair altair] at eo
    obtain ⟨a, b, r, ao, bo, h2, h3⟩ := laws.processEpochAltair_paymentSplit eo
    obtain ⟨j, jo, h4⟩ := laws.epochBeforePayments_split ao
    have h5 : Still run.cached j := by
      rw [processJustificationAndFinalization_eq jo]
      rfl
    have h6 : Still a b := by
      split at bo
      · rw [liftAccessor_ok] at bo
        rw [processBuilderPendingPayments_eq bo]
        rfl
      · cases bo
        exact laws.refl _
    have h7 : Still r (processParticipationFlagUpdates r altair) := rfl
    exact laws.trans h5 (laws.trans h4 (laws.trans h6 (laws.trans h2 (laws.trans h7 h3))))
  · rw [same]
    exact laws.refl _
end

section
variable {p : Preset} {f : Fork} {s : BeaconState p f} {g : .glamsterdam ≤ f}

private theorem sum_named {n : ValidatorIndex} : ∀ (l : List Withdrawal) (a : Gwei) {r : Gwei},
    l.foldlM (init := a) (fun sum w =>
      if w.validatorIndex = n then liftArith (Uint64.addChecked sum w.amount) else pure sum) =
        .ok r →
    r.toNat = a.toNat + withdrawnFrom l.toArray n
  | [], a, r, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp [withdrawnFrom]
  | w :: l, a, r, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨m, mo, h⟩ := bind_ok_iff.mp h
    rw [sum_named l m h, withdrawnFrom_cons]
    by_cases q : w.validatorIndex = n
    · rw [ite_eq_left q] at mo ⊢
      rw [liftArith, mapError_ok_iff] at mo
      have := Uint64.addChecked_ok_iff.mp mo
      omega
    · rw [ite_eq_right q] at mo ⊢
      cases mo
      omega

private theorem left_eq {i : BuilderIndex} {ws : Array Withdrawal} {l : Gwei}
    (h : getBuilderBalanceAfterWithdrawals s g i ws = .ok l) :
    ∃ b, getBuilder s g i = .ok b ∧
      l.toNat = b.balance.toNat - withdrawnFrom ws (convertBuilderIndexToValidatorIndex i) := by
  unfold getBuilderBalanceAfterWithdrawals at h
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨a, ao, b, e, rfl⟩ := h
  rw [← Array.foldlM_toList] at ao
  have := sum_named _ _ ao
  refine ⟨b, e, ?_⟩
  rw [Uint64.toNat_saturatingSub, this]
  simp [withdrawnFrom]

/-- The sweep visits all builders or fills the payload, paying each due builder in full. -/
private theorem sweep {prior : Array Withdrawal} {E : Epoch} {n : Nat} {lim : UInt64}
    -- The builder count fits in 40 bits.
    (fit : n ≤ 2 ^ 40) :
    -- Resulting invariant of the helper step.
    ∀ (v : Nat) (w : Array Withdrawal) (x : WithdrawalIndex) (i : BuilderIndex) (k : Nat)
      {r : WithdrawalsPart},
    i.toNat < n →
    getBuildersSweepWithdrawals.loop s g prior E n lim v w x i k = .ok r →
    ∃ m, r.processedCount = k + m ∧ m ≤ v ∧ r.withdrawals.size ≤ w.size + m ∧
      -- Resulting invariant of the helper step.
      (m = v ∨ lim.toNat ≤ prior.size + r.withdrawals.size) ∧
      -- Resulting invariant of the helper step.
      (∀ a, withdrawnFrom w a ≤ withdrawnFrom r.withdrawals a) ∧
      -- Resulting invariant of the helper step.
      (∀ j < m, ∀ (e : BuilderIndex) (b : Builder), (i.toNat + j) % n = e.toNat →
        getBuilder s g e = .ok b → b.withdrawableEpoch ≤ E →
        b.balance.toNat ≤ withdrawnFrom prior (convertBuilderIndexToValidatorIndex e) +
          withdrawnFrom r.withdrawals (convertBuilderIndexToValidatorIndex e)) ∧
      -- Resulting invariant of the helper step.
      ∀ y ∈ r.withdrawals.toList, y ∈ w.toList ∨ ∃ e b, getBuilder s g e = .ok b ∧
        -- Resulting invariant of the helper step.
        y.validatorIndex = convertBuilderIndexToValidatorIndex e ∧
        -- Resulting invariant of the helper step.
        y.address = b.executionAddress ∧
        -- Resulting invariant of the helper step.
        b.balance.toNat ≤ withdrawnFrom prior (convertBuilderIndexToValidatorIndex e) +
          withdrawnFrom r.withdrawals (convertBuilderIndexToValidatorIndex e)
  | 0, w, _, _, k, _, _, h => by
    simp only [getBuildersSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨0, rfl, Nat.le_refl _, Nat.le_refl _, .inl rfl, fun _ => Nat.le_refl _,
      fun _ q => absurd q (Nat.not_lt_zero _), fun _ h => .inl h⟩
  | v + 1, w, x, i, k, r, inside, h => by
    simp only [getBuildersSweepWithdrawals.loop] at h
    by_cases full : lim.toNat ≤ prior.size + w.size
    · rw [ite_eq_left full] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨0, rfl, Nat.zero_le _, Nat.le_refl _, .inr full, fun _ => Nat.le_refl _,
        fun _ q => absurd q (Nat.not_lt_zero _), fun _ h => .inl h⟩
    rw [ite_eq_right full] at h
    simp only [bind_ok_iff, liftAccessor_ok] at h
    obtain ⟨b, eb, l, lo, h⟩ := h
    obtain ⟨b', eb', lv⟩ := left_eq lo
    cases eb.symm.trans eb'
    rw [withdrawnFrom_append] at lv
    obtain ⟨w', x', y, step, yo, h⟩ : ∃ (w' : Array Withdrawal) (x' : WithdrawalIndex) (y : UInt64),
        (w'.size ≤ w.size + 1 ∧ (∀ a, withdrawnFrom w a ≤ withdrawnFrom w' a) ∧
        (b.withdrawableEpoch ≤ E → b.balance.toNat ≤
          withdrawnFrom prior (convertBuilderIndexToValidatorIndex i) +
            withdrawnFrom w' (convertBuilderIndexToValidatorIndex i)) ∧
        ∀ y ∈ w'.toList, y ∈ w.toList ∨
          y.validatorIndex = convertBuilderIndexToValidatorIndex i ∧
          y.address = b.executionAddress ∧ b.withdrawableEpoch ≤ E) ∧
        liftArith (Uint64.addChecked i 1) = .ok y ∧
        getBuildersSweepWithdrawals.loop s g prior E n lim v w' x' (y.toNat % n).toUInt64 (k + 1) =
          .ok r := by
      by_cases q : b.withdrawableEpoch ≤ E ∧ 0 < l
      · rw [ite_eq_left q] at h
        simp only [bind_ok_iff, liftAccessor_ok] at h
        obtain ⟨⟨w', x'⟩, a, y, yo, h⟩ := h
        simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at a
        obtain ⟨_, _, rfl, rfl⟩ := a
        refine ⟨_, _, y, ⟨by simp, fun a => ?_, fun _ => ?_, fun y m => ?_⟩, yo, h⟩
        · rw [withdrawnFrom_push]; omega
        · rw [withdrawnFrom_push, ite_eq_left rfl]
          dsimp only
          omega
        · rw [Array.toList_push, List.mem_append, List.mem_singleton] at m
          rcases m with m | rfl
          · exact .inl m
          · exact .inr ⟨rfl, rfl, q.1⟩
      · rw [ite_eq_right q] at h
        simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq,
          exists_eq_left'] at h
        obtain ⟨y, yo, h⟩ := h
        refine ⟨w, x, y,
          ⟨by omega, fun _ => Nat.le_refl _, fun due => ?_, fun _ m => .inl m⟩, yo, h⟩
        have : ¬ 0 < l := fun h => q ⟨due, h⟩
        rw [UInt64.lt_iff_toNat_lt] at this
        simp only [UInt64.toNat_zero] at this
        omega
    rw [liftArith, mapError_ok_iff] at yo
    have yn := Uint64.addChecked_ok_iff.mp yo
    have one : (1 : UInt64).toNat = 1 := rfl
    have lt : y.toNat % n < n := Nat.mod_lt _ (by omega)
    have small : (y.toNat % n).toUInt64.toNat = y.toNat % n := Uint64.toNat_toUInt64 (by omega)
    obtain ⟨m, count, le, size, stop, grows, paid, named⟩ :=
      sweep fit v w' x' _ (k + 1) (by rw [small]; exact lt) h
    refine ⟨m + 1, by omega, by omega, by omega, by omega,
      fun a => Nat.le_trans (step.2.1 a) (grows a), fun j jm e b2 at_ e2 due => ?_, fun q qm => ?_⟩
    rotate_left
    · rcases named q qm with m | m
      · rcases step.2.2.2 q m with m | ⟨h1, h2, due⟩
        · exact .inl m
        · exact .inr ⟨i, b, eb, h1, h2,
            Nat.le_trans (step.2.2.1 due) (Nat.add_le_add_left (grows _) _)⟩
      · exact .inr m
    cases j with
    | zero =>
      rw [Nat.add_zero, Nat.mod_eq_of_lt inside] at at_
      obtain rfl := UInt64.toNat_inj.mp at_
      cases eb.symm.trans e2
      exact Nat.le_trans (step.2.2.1 due) (Nat.add_le_add_left (grows _) _)
    | succ j =>
      refine paid j (by omega) e b2 ?_ e2 due
      rw [small, ← at_, Nat.mod_add_mod]
      congr 1
      omega

/-- The partial withdrawals stay within their own limit. -/
private theorem partials {prior : Array Withdrawal} {E : Epoch} {lim : Nat} :
    ∀ (q : List PendingPartialWithdrawal) (w : Array Withdrawal) (x : WithdrawalIndex) (k : Nat)
      {r : WithdrawalsPart},
    prior.size + w.size ≤ lim →
    getPendingPartialWithdrawals.loop s prior E lim q w x k = .ok r →
    prior.size + r.withdrawals.size ≤ lim
  | [], _, _, _, _, a, h => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact a
  | y :: q, w, x, k, r, a, h => by
    simp only [getPendingPartialWithdrawals.loop] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact a
    rename_i room
    simp only [bind_ok_iff, liftAccessor_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · simp only [bind_ok_iff, liftAccessor_ok] at h
      obtain ⟨⟨w', x'⟩, a', h⟩ := h
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at a'
      obtain ⟨_, _, rfl, rfl⟩ := a'
      refine partials q _ _ _ ?_ h
      simp only [Array.size_push]; omega
    · exact partials q _ _ _ a h
end

section
variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
  {gloas : .glamsterdam ≤ fork} {V : Worth}

abbrev epochSize (preset : Preset) := preset.SLOTS_PER_EPOCH.toNat

abbrev parentPosition (state : BeaconState preset fork) :=
  (parentPaymentPosition state).map UInt64.toNat

abbrev paymentQueue (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :=
  (state.builderPendingWithdrawals gloas).data.toList

structure Worth where
  of : BuilderIndex → Gwei → Nat
  zero : ∀ j, of j 0 = 0

abbrev worth (V : Worth) (withdrawal : BuilderPendingWithdrawal) :=
  V.of withdrawal.builderIndex withdrawal.amount

abbrev owe (V : Worth) (queue : List BuilderPendingWithdrawal) :=
  (queue.map (worth V)).sum

abbrev bidWorth (V : Worth) (bid : ExecutionPayloadBid preset fork) :=
  V.of bid.builderIndex bid.value

private theorem owe_append {V : Worth} (a b : List BuilderPendingWithdrawal) :
    owe V (a ++ b) = owe V a + owe V b := by
  simp [owe]

abbrev slotWorth (V : Worth) (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (position : Nat) :=
  worth V (paymentAt state gloas position).withdrawal

abbrev sumPositions (count : Nat) (value : Nat → Nat) :=
  ((List.range count).map value).sum

abbrev opened (V : Worth) (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (position : Nat) :=
  if parentPosition state = some position then 0 else slotWorth V state gloas position

def book (V : Worth) (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    : Nat :=
  owe V (paymentQueue state gloas) +
    sumPositions (2 * epochSize preset) (opened V state gloas) +
      bidWorth V (state.latestExecutionPayloadBid gloas)

abbrev ParentFacts (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Prop :=
  ∀ position, (parentPaymentPosition state).map UInt64.toNat = some position →
    (paymentAt state gloas position).weight = 0 ∧
      ((paymentAt state gloas position).withdrawal.amount = 0 ∨
        ((paymentAt state gloas position).withdrawal.amount =
            (state.latestExecutionPayloadBid gloas).value ∧
          (paymentAt state gloas position).withdrawal.builderIndex =
            (state.latestExecutionPayloadBid gloas).builderIndex))

structure AccountFacts (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) : Prop where
  parent : ParentFacts state gloas
  later : ∀ offset < preset.SLOTS_PER_EPOCH.toNat,
    (state.latestBlockHeader.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
      state.latestBlockHeader.slot.toNat % preset.SLOTS_PER_EPOCH.toNat < offset) →
    (paymentAt state gloas (preset.SLOTS_PER_EPOCH.toNat + offset)).weight = 0 ∧
      (paymentAt state gloas (preset.SLOTS_PER_EPOCH.toNat + offset)).withdrawal.amount = 0

private theorem book_eq (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) :
    book V state gloas =
      owe V (paymentQueue state gloas) +
        sumPositions (2 * epochSize preset) (opened V state gloas) +
          bidWorth V (state.latestExecutionPayloadBid gloas) := rfl

private theorem sumPositions_le {count : Nat} {f g : Nat → Nat}
    (each : ∀ i < count, f i ≤ g i) : sumPositions count f ≤ sumPositions count g :=
  sum_map_le_sum_map fun i member => each i (List.mem_range.mp member)

private theorem sumPositions_congr {count : Nat} {f g : Nat → Nat}
    (each : ∀ i < count, f i = g i) : sumPositions count f = sumPositions count g :=
  Nat.le_antisymm (sumPositions_le fun i hi => Nat.le_of_eq (each i hi))
    (sumPositions_le fun i hi => Nat.le_of_eq (each i hi).symm)

private theorem sumPositions_halves (count : Nat) (f : Nat → Nat) :
    sumPositions (2 * count) f = sumPositions count f +
      sumPositions count (fun i => f (count + i)) := by
  simp only [sumPositions, Nat.two_mul, List.range_add, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

private theorem owe_filter_positions
    (withdrawal : Nat → BuilderPendingWithdrawal) (keep : Nat → Prop) [DecidablePred keep]
    (positions : List Nat) :
    owe V ((positions.filter fun i => decide (keep i)).map withdrawal) =
      (positions.map fun i => if keep i then worth V (withdrawal i) else 0).sum := by
  induction positions with
  | nil => rfl
  | cons i rest ih =>
    by_cases kept : keep i <;> simp [owe, kept] at ih ⊢ <;> rw [ih]

private theorem worth_empty :
    worth V BuilderPendingPayment.empty.withdrawal = 0 := by
  simp [BuilderPendingPayment.empty, worth, V.zero]

private theorem parentPosition_eq
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    (state : BeaconState preset fork) :
    -- Resulting invariant of the helper step.
    parentPosition state =
      if state.latestBlockHeader.slot.toNat / epochSize preset =
          state.slot.toNat / epochSize preset then
        some (epochSize preset + state.latestBlockHeader.slot.toNat % epochSize preset)
      else if state.latestBlockHeader.slot.toNat / epochSize preset =
          state.slot.toNat / epochSize preset - 1 then
        some (state.latestBlockHeader.slot.toNat % epochSize preset)
      else none :=
  slotPaymentPosition_map_toNat positive.slotsPerEpoch_bounds state state.latestBlockHeader.slot

private theorem parentPosition_lt (positive : preset.PaymentQuorumPositive)
    {position : Nat} (located : parentPosition state = some position) :
    position < 2 * epochSize preset := by
  rw [parentPosition_eq positive state] at located
  dsimp only [epochSize] at located ⊢
  have offset := Nat.mod_lt state.latestBlockHeader.slot.toNat positive.slotsPerEpoch_bounds.1
  split at located
  · have := Option.some.inj located
    omega
  · split at located
    · have := Option.some.inj located
      omega
    · nomatch located

private theorem account_same_epoch
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    -- Premise of the helper step.
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    -- Premise of the helper step.
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    -- Premise of the helper step.
    (queue : paymentQueue after gloas = paymentQueue state gloas)
    -- Premise of the helper step.
    (payments : ∀ i, paymentAt after gloas i = paymentAt state gloas i)
    -- Premise of the helper step.
    (epoch : after.slot.toNat / epochSize preset = state.slot.toNat / epochSize preset)
    (holds : ParentFacts state gloas) :
    -- Resulting invariant of the helper step.
    ParentFacts after gloas ∧
      -- Resulting invariant of the helper step.
      book V after gloas =
        book V state gloas := by
  have position : parentPosition after = parentPosition state := by
    rw [parentPosition_eq positive after, parentPosition_eq positive state, header, epoch]
  refine ⟨?_, ?_⟩
  · intro i found
    change parentPosition after = some i at found
    rw [payments, bid]
    exact holds i (position.symm.trans found)
  · have sums : sumPositions (2 * epochSize preset) (opened V after gloas) =
        sumPositions (2 * epochSize preset) (opened V state gloas) :=
      sumPositions_congr fun i _ => by simp only [opened, slotWorth, position, payments]
    simp only [book_eq, queue, bid, sums]

private theorem account_next_epoch
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    -- Premise of the helper step.
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    -- Premise of the helper step.
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    -- Premise of the helper step.
    {quorum : Gwei} (quorumPos : 0 < quorum)
    -- Premise of the helper step.
    (queue : paymentQueue after gloas = paymentQueue state gloas ++
      releasedPayments (state.builderPendingPayments gloas).elements.toList
        (epochSize preset) quorum)
    -- Premise of the helper step.
    (payments : after.builderPendingPayments gloas =
      shiftPayments (state.builderPendingPayments gloas))
    -- Premise of the helper step.
    (epoch : after.slot.toNat / epochSize preset = state.slot.toNat / epochSize preset + 1)
    (holds : ParentFacts state gloas) :
    -- Resulting invariant of the helper step.
    ParentFacts after gloas ∧
      -- Resulting invariant of the helper step.
      book V after gloas ≤
        book V state gloas := by
  let size := epochSize preset
  let offset := state.latestBlockHeader.slot.toNat % size
  let oldEpoch := state.slot.toNat / size
  let headerEpoch := state.latestBlockHeader.slot.toNat / size
  have offsetLt : offset < size := Nat.mod_lt _ positive.slotsPerEpoch_bounds.1
  have oldPosition : parentPosition state =
      if headerEpoch = oldEpoch then some (size + offset)
      else if headerEpoch = oldEpoch - 1 then some offset else none :=
    parentPosition_eq positive state
  have nextPosition : parentPosition after =
      if headerEpoch = oldEpoch + 1 then some (size + offset)
      else if headerEpoch = oldEpoch then some offset else none := by
    rw [parentPosition_eq positive after, header, epoch, Nat.add_sub_cancel]
  have newFirst : headerEpoch = oldEpoch → parentPosition after = some offset := by
    intro same
    simp [nextPosition, same]
  have late : ∀ i, size ≤ i → paymentAt after gloas i = .empty :=
    fun _ beyond => paymentAt_shiftPayments_late payments beyond
  refine ⟨?_, ?_⟩
  · intro i found
    change parentPosition after = some i at found
    rw [nextPosition] at found
    split at found
    · have eq := Option.some.inj found
      rw [← eq, late (size + offset) (Nat.le_add_right _ _)]
      exact ⟨rfl, .inl rfl⟩
    · split at found
      · rename_i same
        have eq := Option.some.inj found
        rw [← eq, paymentAt_shiftPayments_early payments offsetLt, Nat.add_comm offset size, bid]
        exact holds (size + offset) (by simp [oldPosition, same])
      · nomatch found
  · let release := fun i =>
      if quorum ≤ (paymentAt state gloas i).weight then slotWorth V state gloas i else 0
    have released : owe V
        (releasedPayments (state.builderPendingPayments gloas).elements.toList size quorum) =
        sumPositions size release := by
      rw [releasedPayments_eq_map]
      exact owe_filter_positions _ _ _
    have emptySecond : sumPositions size (fun i => opened V after gloas (size + i)) =
        0 := by
      rw [List.sum_eq_zero_iff_forall_eq_nat]
      intro value member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      simp only [opened, slotWorth, late _ (by omega : size ≤ size + i),
        worth_empty, ite_self]
    have firstBound : sumPositions size release ≤
        sumPositions size (opened V state gloas) := by
      apply sumPositions_le
      intro i _
      by_cases parent : parentPosition state = some i
      · -- The latest payment has no weight, so a positive quorum cannot release it.
        have weight := (holds i parent).1
        simp [release, opened, weight, parent, UInt64.not_le.mpr quorumPos]
      · simp only [opened, ite_eq_right parent, release]
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
    have secondBound : sumPositions size (opened V after gloas) ≤
        sumPositions size (fun i => opened V state gloas (size + i)) := by
      apply sumPositions_le
      intro i inside
      have moved := paymentAt_shiftPayments_early payments inside
      rw [Nat.add_comm i size] at moved
      by_cases parent : parentPosition state = some (size + i)
      · -- The shifted entry remains the latest payment and stays outside the pending sum.
        have same : headerEpoch = oldEpoch := by
          by_cases same : headerEpoch = oldEpoch
          · exact same
          · rw [oldPosition, ite_eq_right same] at parent
            split at parent
            · have := Option.some.inj parent
              omega
            · nomatch parent
        have eq : offset = i := by
          rw [oldPosition, ite_eq_left same] at parent
          have := Option.some.inj parent
          omega
        simp [opened, parent, newFirst same, eq]
      · simp only [opened, ite_eq_right parent, slotWorth, moved]
        split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
    simp only [book_eq]
    rw [queue, owe_append, released, bid,
      sumPositions_halves size (opened V after gloas),
      sumPositions_halves size (opened V state gloas), emptySecond]
    omega

private theorem account_advanceSlot (positive : preset.PaymentQuorumPositive)
    (holds : ParentFacts state gloas)
    (computed : advanceSlot config checks state = .ok after) :
    ParentFacts after gloas ∧
      book V after gloas ≤
        book V state gloas := by
  obtain ⟨next, cached, nextNat, -, cache, branch⟩ := advanceSlot_builderSplit (gloas := gloas)
    computed
  rcases branch with ⟨inside, rfl⟩ | ⟨boundary, pending, paid, -, before, paidOk, tail⟩
  · have epoch := nextSlot_epoch_of_inside (preset := preset) nextNat inside
    have result := account_same_epoch (V := V) (after := { cached with slot := next }) positive
      cache.headerSlot (congrFun cache.bid gloas)
      (congrArg (fun f => (f gloas).data.toList) cache.withdrawals)
      (cache.paymentAt gloas) epoch holds
    exact ⟨result.1, Nat.le_of_eq (result.2)⟩
  · have frame := cache.trans before
    obtain ⟨quorum, found, queued, shifted⟩ := processBuilderPendingPayments_spec paidOk
    have fields := processBuilderPendingPayments_eq paidOk
    apply account_next_epoch positive (quorum := quorum)
    · exact tail.headerSlot.trans ((congrArg (·.latestBlockHeader.slot) fields).trans
        frame.headerSlot)
    · exact (congrFun tail.bid gloas).trans
        ((congrArg (·.latestExecutionPayloadBid gloas) fields).trans (congrFun frame.bid gloas))
    · exact getBuilderPaymentQuorumThreshold_pos positive found
    · change (after.builderPendingWithdrawals gloas).data.toList = _
      rw [tail.withdrawals, queued, frame.withdrawals, frame.payments]
    · rw [tail.payments, shifted, frame.payments]
    · rw [tail.slot]
      exact nextSlot_epoch_of_boundary (preset := preset) nextNat boundary
    · exact holds

private theorem parentPayment_value_le (holds : AccountFacts state gloas)
    {position : Nat} (found : parentPosition state = some position) :
    slotWorth V state gloas position ≤
      bidWorth V (state.latestExecutionPayloadBid gloas) := by
  rcases (holds.parent position found).2 with zero | ⟨amount, builder⟩
  · simp [slotWorth, worth, V.zero, zero]
  · simp only [slotWorth, worth, bidWorth, builder, amount, Nat.le_refl]

private theorem owe_optionalWithdrawal_le
    (withdrawal : BuilderPendingWithdrawal) :
    owe V (if 0 < withdrawal.amount then [withdrawal] else []) ≤
      worth V withdrawal := by
  split
  · simp [owe, worth]
  · exact Nat.zero_le _

private theorem account_settleParentPayment
    (holds : AccountFacts state gloas)
    (computed : settleParentPayment state gloas = .ok after) :
    owe V (paymentQueue after gloas) +
      sumPositions (2 * epochSize preset) (slotWorth V after gloas) ≤
      book V state gloas := by
  cases located : parentPaymentPosition state with
  | none =>
    have absent : parentPosition state = none := by simp [parentPosition, located]
    have unchanged : after.builderPendingPayments = state.builderPendingPayments := by
      unfold settleParentPayment at computed
      rw [located] at computed
      dsimp only at computed
      split at computed <;> cases computed <;> rfl
    have computesQueue : paymentQueue after gloas = paymentQueue state gloas ++
        (if 0 < (state.latestExecutionPayloadBid gloas).value then
          [latestBidWithdrawal state gloas] else []) := by
      unfold settleParentPayment at computed
      rw [located] at computed
      dsimp only at computed
      split at computed <;> rename_i paid
      · cases computed
        simp [paymentQueue, paid, latestBidWithdrawal, bidPayment]
      · cases computed
        simp [paid]
    have pending : sumPositions (2 * epochSize preset) (slotWorth V after gloas) =
        sumPositions (2 * epochSize preset) (opened V state gloas) :=
      sumPositions_congr fun i _ => by
        simp [opened, absent, slotWorth, paymentAt, unchanged]
    have appended := owe_optionalWithdrawal_le (V := V) (latestBidWithdrawal state gloas)
    change owe V (if 0 < (state.latestExecutionPayloadBid gloas).value then
      [latestBidWithdrawal state gloas] else []) ≤
        bidWorth V (state.latestExecutionPayloadBid gloas) at appended
    simp only [book_eq]
    rw [computesQueue, owe_append, pending]
    omega
  | some position =>
    have found : parentPosition state = some position.toNat := by simp [parentPosition, located]
    have settled : settleBuilderPayment state gloas position = .ok after := by
      simpa only [settleParentPayment, located, liftAccessor_ok] using computed
    obtain ⟨inside, filled, queued⟩ := settleBuilderPayment_spec settled
    have entry := paymentAt_of_lt (state := state) (gloas := gloas) inside
    have appended := Nat.le_trans
      (owe_optionalWithdrawal_le (V := V) (paymentAt state gloas position.toNat).withdrawal)
      (parentPayment_value_le holds found)
    rw [entry] at appended
    have here : paymentAt after gloas position.toNat = .empty := by
      rw [paymentAt_set filled, ite_eq_left rfl]
    have ledger := add_sum_map_range_le (count := 2 * epochSize preset)
      (f := slotWorth V after gloas) (g := opened V state gloas)
      (a := owe V (paymentQueue after gloas))
      (c := owe V (paymentQueue state gloas) +
        bidWorth V (state.latestExecutionPayloadBid gloas))
      inside (by
        dsimp only [paymentQueue]
        rw [queued, owe_append]
        dsimp only
        simp only [slotWorth, here, worth_empty, opened, found, Nat.add_zero]
        omega) (fun i _ apart => by
        simp only [slotWorth, paymentAt_set filled, ite_eq_right apart, opened, found,
          Option.some.injEq, ite_eq_right (Ne.symm apart), Nat.le_refl])
    simp only [book_eq, sumPositions] at ledger ⊢
    omega

private theorem account_parentPayload
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    {body : BeaconBlockBody preset fork}
    (holds : AccountFacts state gloas)
    -- Premise of the helper step.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- Resulting invariant of the helper step.
    (∀ i, paymentAt after gloas i = paymentAt state gloas i ∨
      paymentAt after gloas i = .empty) ∧
      -- Resulting invariant of the helper step.
      owe V (paymentQueue after gloas) +
        sumPositions (2 * epochSize preset) (slotWorth V after gloas) ≤
          book V state gloas := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, same⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, requested, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · subst after
    refine ⟨fun _ => .inl rfl, ?_⟩
    cases located : parentPosition state with
    | none =>
      have kept : sumPositions (2 * epochSize preset) (opened V state gloas) =
          sumPositions (2 * epochSize preset) (slotWorth V state gloas) :=
        sumPositions_congr fun i _ => by simp [opened, located]
      rw [book_eq, kept]
      exact Nat.le_add_right _ _
    | some position =>
      have inside : position < 2 * epochSize preset := parentPosition_lt positive located
      have ledger := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := slotWorth V state gloas) (g := opened V state gloas)
        (a := owe V (paymentQueue state gloas))
        (c := owe V (paymentQueue state gloas) +
          bidWorth V (state.latestExecutionPayloadBid gloas))
        inside (by
          simp only [opened, located, ↓reduceIte, Nat.add_zero]
          exact Nat.add_le_add_left (parentPayment_value_le holds located) _)
        (fun i _ apart => by simp [opened, located, Ne.symm apart])
      simp only [book_eq, sumPositions] at ledger ⊢
      omega
  · have validators := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
    obtain ⟨-, payments, withdrawals, -⟩ := builderRequests_paymentFields buildersOk exitsOk
    have voluntary := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
      (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest requestedOk
    have read : ∀ i, paymentAt requested gloas i = paymentAt settled gloas i :=
      fun i => by simp only [paymentAt, voluntary.payments, payments, validators.payments]
    refine ⟨fun i => ?_, ?_⟩
    · change paymentAt requested gloas i = _ ∨ paymentAt requested gloas i = _
      rw [read]
      exact paymentAt_settleParentPayment settledOk i
    · change owe V (paymentQueue requested gloas) +
        sumPositions _ (slotWorth V requested gloas) ≤ _
      rw [show paymentQueue requested gloas = paymentQueue settled gloas by
        simp only [paymentQueue, voluntary.withdrawals, withdrawals, validators.withdrawals]]
      have kept : sumPositions (2 * epochSize preset) (slotWorth V requested gloas) =
          sumPositions (2 * epochSize preset) (slotWorth V settled gloas) :=
        sumPositions_congr fun i _ => by simp only [slotWorth, read]
      rw [kept]
      exact account_settleParentPayment holds settledOk

abbrev currentPaymentPosition (preset : Preset) (slot : Slot) : Nat :=
  epochSize preset + slot.toNat % epochSize preset

private theorem mod_lt_of_div_eq {first second size : Nat} (older : first < second)
    (same : first / size = second / size) : first % size < second % size := by
  have firstEq := Nat.div_add_mod first size
  have secondEq := Nat.div_add_mod second size
  rw [same] at firstEq
  generalize size * (second / size) = start at firstEq secondEq
  omega

structure AccountOperations (gloas : .glamsterdam ≤ fork)
    (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  queue : paymentQueue after gloas = paymentQueue state gloas
  each : ∀ i, paymentAt after gloas i = paymentAt state gloas i ∨
    paymentAt after gloas i = .empty ∨
    ((paymentAt after gloas i).withdrawal = (paymentAt state gloas i).withdrawal ∨
      (paymentAt after gloas i).withdrawal = BuilderPendingPayment.empty.withdrawal) ∧
      i < currentPaymentPosition preset state.slot

private theorem AccountOperations.of_frame (frame : BuilderFrame state after) :
    AccountOperations gloas state after :=
  ⟨frame.slot, congrArg (fun f => (f gloas).data.toList) frame.withdrawals,
    fun i => .inl (frame.paymentAt gloas i)⟩

private theorem AccountOperations.trans {mid : BeaconState preset fork}
    (first : AccountOperations gloas state mid) (second : AccountOperations gloas mid after) :
    AccountOperations gloas state after := by
  refine ⟨second.slot.trans first.slot, second.queue.trans first.queue, fun i => ?_⟩
  rcases second.each i with same | empty | ⟨kept | emptyW, earlier⟩
  · rw [same]
    exact first.each i
  · exact .inr (.inl empty)
  · rw [first.slot] at earlier
    rcases first.each i with same | empty | ⟨withdrawal | emptyW, -⟩
    · rw [same] at kept
      exact .inr (.inr ⟨.inl kept, earlier⟩)
    · rw [empty] at kept
      exact .inr (.inr ⟨.inr kept, earlier⟩)
    · exact .inr (.inr ⟨.inl (kept.trans withdrawal), earlier⟩)
    · exact .inr (.inr ⟨.inr (kept.trans emptyW), earlier⟩)
  · rw [first.slot] at earlier
    exact .inr (.inr ⟨.inr emptyW, earlier⟩)

private theorem AccountOperations.slash {slashed : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (computed : slashValidator config state slashed whistleblower = .ok after) :
    AccountOperations gloas state after := by
  obtain ⟨last, proposer, frame, rfl⟩ :=
    slashValidator_eq_cancelProposerPayments (gloas := gloas) computed
  refine (AccountOperations.of_frame frame).trans ⟨rfl, rfl, fun i => ?_⟩
  rw [paymentAt_cancelProposerPayments]
  split
  · exact .inr (.inl rfl)
  · exact .inl rfl

private theorem AccountOperations.recordPaymentWeight (positive : preset.PaymentQuorumPositive)
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex} (older : data.slot < state.slot)
    (epoch : current = true → computeEpochAtSlot preset data.slot = getCurrentEpoch state)
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    AccountOperations gloas state after := by
  have olderNat := UInt64.lt_iff_toNat_lt.mp older
  have positionLt : attestationPaymentPosition preset current data.slot <
      currentPaymentPosition preset state.slot := by
    have offset := Nat.mod_lt data.slot.toNat positive.slotsPerEpoch_bounds.1
    unfold attestationPaymentPosition currentPaymentPosition epochSize
    cases current
    · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero,
        Nat.zero_add, UInt64.toNat_mod]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · have same := congrArg UInt64.toNat (epoch rfl)
      rw [computeEpochAtSlot, UInt64.toNat_div, getCurrentEpoch_toNat] at same
      have offsetLt := mod_lt_of_div_eq olderNat same
      simp only [↓reduceIte, UInt64.toNat_add, UInt64.toNat_mod]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.add_lt_add_left offsetLt _)
  have fields := recordPaymentWeight_eq computed
  refine ⟨congrArg (·.slot) fields, by rw [fields], fun i => ?_⟩
  by_cases same : i = attestationPaymentPosition preset current data.slot
  · exact .inr (.inr ⟨.inl (paymentAt_recordPaymentWeight_withdrawal computed i),
      (by rwa [same])⟩)
  · exact .inl (paymentAt_recordPaymentWeight_other computed same)

private theorem accountOperations_processOperations (positive : preset.PaymentQuorumPositive)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    AccountOperations gloas state after :=
  processOperations_of_steps (gloas := gloas) (AccountOperations gloas) AccountOperations.trans
    AccountOperations.of_frame AccountOperations.slash
    (fun older epoch weighed => .recordPaymentWeight positive older epoch weighed) computed

private theorem account_bid {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    signed.message.slot = state.slot ∧ paymentQueue after gloas = paymentQueue state gloas ∧
      ∀ i, ∃ proposer, paymentAt after gloas i =
        if i = currentPaymentPosition preset state.slot ∧ 0 < signed.message.value then
          bidPayment signed.message proposer else paymentAt state gloas i := by
  obtain ⟨checked, recorded, recordOk, rfl⟩ := processExecutionPayloadBid_ok computed
  have slot := (checkExecutionPayloadBid_ok_iff.mp checked).2.2.1
  by_cases paid : 0 < signed.message.value
  · obtain ⟨proposer, position, -, placed, rfl⟩ := recordBidPayment_of_pos paid recordOk
    rw [slot, UInt64.toNat_mod] at placed
    refine ⟨slot, rfl, fun i => ⟨proposer, ?_⟩⟩
    rw [paymentAt_set (state := state) rfl]
    simp only [placed, paid, and_true]
  · have free : signed.message.value = 0 :=
      Classical.byContradiction fun nonzero => paid (UInt64.pos_iff_ne_zero.mpr nonzero)
    rw [recordBidPayment_of_value_eq_zero free, Except.ok.injEq] at recordOk
    subst recorded
    exact ⟨slot, rfl, fun i => ⟨0, (by simp [paid, paymentAt])⟩⟩

private theorem account_processBlock
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    {block : BeaconBlock preset fork} (holds : AccountFacts state gloas)
    -- Premise of the helper step.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Resulting invariant of the helper step.
    ∃ parented headed withdrawn, ∃ payload,
      processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
      -- Resulting invariant of the helper step.
      processBlockHeader parented block = .ok headed ∧
      -- Resulting invariant of the helper step.
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      -- Resulting invariant of the helper step.
      ∀ dropped, paymentQueue withdrawn gloas = (paymentQueue headed gloas).drop dropped →
      book V after gloas +
          owe V ((paymentQueue headed gloas).take dropped) ≤
        book V state gloas +
          bidWorth V (block.body.signedExecutionPayloadBid gloas).message := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk,
    withdrawnOk, bidOk, votedFrame, operatedOk, syncedFrame, -, -⟩ :=
    processBlock_gloas_steps gloas computed
  have older := UInt64.lt_iff_toNat_lt.mp
    (latestBlockHeader_slot_lt_of_processBlockHeader parentOk headedOk)
  obtain ⟨parentPayments, parentBound⟩ := account_parentPayload (V := V) positive holds parentOk
  have parentInputs := payloadInputs_processParentExecutionPayload parentOk
  have headerSlot := (processBlockHeader_checks headedOk).1.trans parentInputs.slot
  obtain ⟨_, -, rfl⟩ := processBlockHeader_eq headedOk
  have withdrawInputs := payloadInputs_processWithdrawals withdrawnOk
  refine ⟨parented, _, withdrawn, _, parentOk, headedOk, withdrawnOk, fun dropped dropEq => ?_⟩
  have withdrawPayments := processWithdrawals_payments gloas withdrawnOk
  obtain ⟨-, bidQueue, bidPayments⟩ := account_bid bidOk
  have bidInputs := payloadInputs_processExecutionPayloadBid bidOk
  have bidSlot : bidded.slot = withdrawn.slot := bidInputs.slot
  have bidHeader : bidded.latestBlockHeader = withdrawn.latestBlockHeader :=
    bidInputs.latestBlockHeader
  have operations := accountOperations_processOperations (gloas := gloas) positive operatedOk
  have opsInputs := payloadInputs_processOperations operatedOk
  let bid := (block.body.signedExecutionPayloadBid gloas).message
  let position := currentPaymentPosition preset state.slot
  have withdrawSlot : withdrawn.slot = state.slot := withdrawInputs.slot.trans parentInputs.slot
  have finalSlot : after.slot = state.slot :=
    syncedFrame.slot.trans (operations.slot.trans
      (votedFrame.slot.trans (bidSlot.trans withdrawSlot)))
  have finalHeader : after.latestBlockHeader.slot = state.slot := by
    refine syncedFrame.headerSlot.trans ?_
    rw [opsInputs.latestBlockHeader, votedFrame.headerSlot]
    exact (congrArg (·.slot) bidHeader).trans
      ((congrArg (·.slot) withdrawInputs.latestBlockHeader).trans headerSlot)
  have finalBid : after.latestExecutionPayloadBid gloas = bid := by
    rw [syncedFrame.bid, opsInputs.latestExecutionPayloadBid, votedFrame.bid]
    exact latestExecutionPayloadBid_processExecutionPayloadBid bidOk
  have finalQueue : paymentQueue after gloas = (paymentQueue parented gloas).drop dropped := by
    rw [show paymentQueue after gloas = paymentQueue operated gloas by
      simp only [paymentQueue, syncedFrame.withdrawals], operations.queue,
      show paymentQueue voted gloas = paymentQueue bidded gloas by
        simp only [paymentQueue, votedFrame.withdrawals], bidQueue]
    exact dropEq
  have finalPosition : parentPosition after = some position := by
    rw [parentPosition_eq positive after, finalHeader, finalSlot, ite_eq_left rfl]
  have atVoted : ∀ i, ∃ proposer, paymentAt voted gloas i =
      if i = position ∧ 0 < bid.value then bidPayment bid proposer
      else paymentAt parented gloas i :=
    fun i => by
      obtain ⟨proposer, written⟩ := bidPayments i
      rw [withdrawSlot] at written
      refine ⟨proposer, ?_⟩
      rw [votedFrame.paymentAt, written]
      have kept : paymentAt withdrawn gloas i = paymentAt parented gloas i := by
        unfold paymentAt
        rw [withdrawPayments]
      rw [kept]
  have each : ∀ i, paymentAt after gloas i = paymentAt voted gloas i ∨
      paymentAt after gloas i = .empty ∨
      ((paymentAt after gloas i).withdrawal = (paymentAt voted gloas i).withdrawal ∨
        (paymentAt after gloas i).withdrawal = BuilderPendingPayment.empty.withdrawal) ∧
        i < position :=
    fun i => by
      have step := operations.each i
      rw [votedFrame.slot, bidSlot, withdrawSlot] at step
      simpa only [syncedFrame.paymentAt] using step
  have parentLater : ∀ offset < epochSize preset,
      state.slot.toNat % epochSize preset ≤ offset →
      (paymentAt parented gloas (epochSize preset + offset)).weight = 0 ∧
        (paymentAt parented gloas (epochSize preset + offset)).withdrawal.amount = 0 := by
    intro offset inside past
    rcases parentPayments (epochSize preset + offset) with same | empty
    · rw [same]
      exact holds.later offset inside (fun epoch =>
        Nat.lt_of_lt_of_le (mod_lt_of_div_eq older epoch) past)
    · rw [empty]
      exact ⟨rfl, rfl⟩
  have votedOther : ∀ i, i ≠ position →
      paymentAt voted gloas i = paymentAt parented gloas i := by
    intro i apart
    obtain ⟨_, written⟩ := atVoted i
    simpa [apart] using written
  · have pending : sumPositions (2 * epochSize preset) (opened V after gloas) ≤
        sumPositions (2 * epochSize preset) (slotWorth V parented gloas) := by
      apply sumPositions_le
      intro i _
      by_cases same : i = position
      · subst i
        simp [opened, finalPosition]
      · simp only [opened, finalPosition, Option.some.injEq, ite_eq_right (Ne.symm same)]
        rcases each i with kept | empty | ⟨withdrawal | emptyW, -⟩
        · simp only [slotWorth, kept, votedOther i same, Nat.le_refl]
        · simp only [slotWorth, empty, worth_empty, Nat.zero_le]
        · simp only [slotWorth, withdrawal, votedOther i same, Nat.le_refl]
        · simp only [slotWorth, emptyW, worth_empty, Nat.zero_le]
    have queue := owe_append (V := V) ((paymentQueue parented gloas).take dropped)
      ((paymentQueue parented gloas).drop dropped)
    rw [List.take_append_drop] at queue
    change _ + owe V ((paymentQueue parented gloas).take dropped) ≤ _
    have parent := parentBound
    simp only [book_eq] at parent ⊢
    rw [finalQueue, finalBid]
    dsimp only [bid]
    omega

private theorem parentFacts_of_fresh (fresh : ParentPaymentFresh state gloas) :
    ParentFacts state gloas := fun i found => by
  obtain ⟨position, located, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨weight, amount⟩ := fresh position located
  refine ⟨weight, amount.imp id fun same => ?_⟩
  simp [same, latestBidWithdrawal, bidPayment]

private theorem AccountFacts.of_fresh (positive : preset.PaymentQuorumPositive)
    (fresh : ParentPaymentFresh state gloas) (later : LaterPaymentsEmpty state gloas) :
    AccountFacts state gloas := by
  refine ⟨parentFacts_of_fresh fresh, fun offset inside past => ?_⟩
  · -- Each position of the second half after the latest block is after the parent payment.
    have empty := later (epochSize preset + offset) fun parent located => by
      have found : parentPosition state = some parent.toNat := by simp [parentPosition, located]
      rw [parentPosition_eq positive state] at found
      dsimp only [epochSize] at found ⊢
      have low := Nat.mod_lt state.latestBlockHeader.slot.toNat positive.slotsPerEpoch_bounds.1
      split at found
      · rename_i same
        have := past same
        have := Option.some.inj found
        omega
      · split at found
        · have := Option.some.inj found
          omega
        · nomatch found
    rw [empty]
    exact ⟨rfl, rfl⟩

/-- What a withdrawal takes from builder `i`. -/
def debt (i : BuilderIndex) : Worth where
  of j a := if j = i then a.toNat else 0
  zero _ := by simp

private theorem debt_of {i j : BuilderIndex} {a : Gwei} :
    (debt i).of j a = if j = i then a.toNat else 0 := rfl

private theorem owe_debt {i : BuilderIndex} (l : List BuilderPendingWithdrawal) :
    owe (debt i) l = owedBy i l := rfl

/-- One for each withdrawal with an amount. -/
def unit : Worth where
  of _ a := if a = 0 then 0 else 1
  zero _ := by simp

private theorem owedBy_payments (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) :
    owedBy index ((state.builderPendingPayments gloas).elements.toList.map (·.withdrawal)) =
      sumPositions (2 * epochSize preset) (slotWorth (debt index) state gloas) := by
  have each := sum_map_range_getElem? (fun payment : BuilderPendingPayment =>
    worth (debt index) payment.withdrawal) (state.builderPendingPayments gloas).elements.toList
  rw [Vector.length_toList] at each
  have direct : owedBy index
      ((state.builderPendingPayments gloas).elements.toList.map (·.withdrawal)) =
      ((state.builderPendingPayments gloas).elements.toList.map
        fun payment : BuilderPendingPayment => worth (debt index) payment.withdrawal).sum := by
    simp only [owedBy, List.map_map, Function.comp_def]
    rfl
  rw [direct, ← each]
  apply congrArg List.sum
  apply List.map_congr_left
  intro position _
  simp only [slotWorth, paymentAt, Vector.getElem?_toList]
  cases (state.builderPendingPayments gloas).elements[position]? with
  | none => exact (worth_empty (V := debt index)).symm
  | some payment => rfl

private theorem book_debt (positive : preset.PaymentQuorumPositive)
    (holds : ParentFacts state gloas) (index : BuilderIndex) :
    book (debt index) state gloas =
      pendingBuilderTotal state gloas index + lateBidValue state gloas index := by
  simp only [book_eq, pendingBuilderTotal, owedBy_payments, paymentQueue, owe_debt]
  cases located : parentPaymentPosition state with
  | none =>
    have absent : parentPosition state = none := by simp [parentPosition, located]
    have pending : sumPositions (2 * epochSize preset) (opened (debt index) state gloas) =
        sumPositions (2 * epochSize preset) (slotWorth (debt index) state gloas) :=
      sumPositions_congr fun i _ => by simp [BuilderExit.opened, absent]
    rw [pending]
    have late : latePaymentOpen state gloas = true := by
      unfold latePaymentOpen; rw [located]
    simp [lateBidValue, late, bidWorth, debt_of]
  | some position =>
    have found : parentPosition state = some position.toNat := by simp [parentPosition, located]
    have inside : position.toNat < 2 * epochSize preset := parentPosition_lt positive found
    have split : sumPositions (2 * epochSize preset) (slotWorth (debt index) state gloas) =
        sumPositions (2 * epochSize preset) (opened (debt index) state gloas) +
          slotWorth (debt index) state gloas position.toNat := by
      have up := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := slotWorth (debt index) state gloas) (g := opened (debt index) state gloas)
        (a := 0) (c := slotWorth (debt index) state gloas position.toNat) inside
        (by simp [BuilderExit.opened, found])
        (fun j _ apart => by simp [BuilderExit.opened, found, Ne.symm apart])
      have down := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := opened (debt index) state gloas) (g := slotWorth (debt index) state gloas)
        (a := slotWorth (debt index) state gloas position.toNat) (c := 0) inside
        (by simp [BuilderExit.opened, found])
        (fun j _ apart => by simp [BuilderExit.opened, found, Ne.symm apart])
      simp only [sumPositions] at up down ⊢
      omega
    rw [split]
    rcases (holds position.toNat found).2 with zero | ⟨amount, builder⟩
    · have open_ : latePaymentOpen state gloas = true := by
        unfold latePaymentOpen; rw [located]; dsimp only; simp [zero]
      simp [slotWorth, worth, debt_of, zero, lateBidValue, open_, bidWorth, debt_of]
    · by_cases free : (state.latestExecutionPayloadBid gloas).value = 0
      · simp [slotWorth, worth, debt_of, amount, builder, free, lateBidValue,
          bidWorth, debt_of]
      · have closed : latePaymentOpen state gloas = false := by
          unfold latePaymentOpen; rw [located]; dsimp only; simp [amount, free]
        simp [slotWorth, worth, debt_of, amount, builder, lateBidValue, closed,
          bidWorth, debt_of]
        omega
end

section
variable {p : Preset} {f : Fork} {c : Config} {s t : BeaconState p f}
  {g : .glamsterdam ≤ f} {V : Worth}

private theorem sum_add_le {a b d : Nat → Nat} : ∀ {n : Nat}, (∀ i < n, a i + b i ≤ d i) →
    sumPositions n a + sumPositions n b ≤ sumPositions n d
  | 0, _ => by simp [sumPositions]
  | n + 1, h => by
    have := sum_add_le (n := n) fun i q => h i (by omega)
    have := h n (by omega)
    simp only [sumPositions, List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at *
    omega

private theorem owe_filter {q : BuilderPendingPayment → Bool} : ∀ (l : List BuilderPendingPayment),
    owe V ((l.filter q).map (·.withdrawal)) =
      (l.map fun y => if q y then worth V y.withdrawal else 0).sum
  | [] => rfl
  | y :: l => by
    have ih := owe_filter (q := q) l
    by_cases h : q y = true
    · rw [List.filter_cons_of_pos h]
      simp only [owe, List.map_cons, List.sum_cons, h, ite_true] at ih ⊢
      omega
    · rw [List.filter_cons_of_neg h]
      simp only [owe, List.map_cons, List.sum_cons, h] at ih ⊢
      simp only [Bool.false_eq_true, ite_false]
      omega

private theorem getD_worth {q : BuilderPendingPayment → Bool} : ∀ (o : Option
    BuilderPendingPayment),
    (o.map fun y => if q y then worth V y.withdrawal else 0).getD 0 =
      if q (o.getD .empty) then worth V (o.getD .empty).withdrawal else 0
  | none => by
    have := worth_empty (V := V)
    simp only [Option.map_none, Option.getD_none, this, ite_self]
  | some _ => rfl

private theorem settles_spec {pre : BeaconState p .hegota}
    {registered : Array Cryptography.Bls.BLSPubkey} {quorum : Gwei}
    {payment : BuilderPendingPayment} (settled : settlesAtPq pre registered quorum payment = true) :
    payment.withdrawal.amount ≠ 0 ∧ quorum ≤ payment.weight ∧ ∃ builder,
      getBuilder pre (by decide) payment.withdrawal.builderIndex = .ok builder ∧
        registered.contains builder.pubkey = false := by
  unfold settlesAtPq at settled
  obtain ⟨some, rest⟩ := (Bool.and_eq_true _ _).mp settled
  have amount : payment.withdrawal.amount ≠ 0 := bne_iff_ne.mp some
  generalize getBuilder pre (by decide) payment.withdrawal.builderIndex = r at rest
  rcases r with _ | builder
  · cases rest
  · have rest : (!registered.contains builder.pubkey && decide (quorum ≤ payment.weight)) = true :=
      rest
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at rest
    exact ⟨amount, rest.2, builder, rfl, rest.1⟩

/-- The upgrade to PQ raises no sum over the open payments. -/
private theorem book_pq (positive : p.PaymentQuorumPositive) {pre : BeaconState p .hegota}
    {post : BeaconState p .pq} (holds : ParentFacts pre (by decide))
    (ok : upgradeToPq c pre = .ok post) :
    book V post (by decide) ≤ book V pre (by decide) := by
  obtain ⟨quorum, found, queue⟩ := upgradeToPq_builderPendingWithdrawals ok
  have least := getBuilderPaymentQuorumThreshold_pos positive found
  have payments := upgradeToPq_builderPendingPayments ok
  obtain ⟨position, value, index⟩ : parentPaymentPosition post = parentPaymentPosition pre ∧
      (post.latestExecutionPayloadBid (by decide)).value =
        (pre.latestExecutionPayloadBid (by decide)).value ∧
      (post.latestExecutionPayloadBid (by decide)).builderIndex =
        (pre.latestExecutionPayloadBid (by decide)).builderIndex := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp ok
    exact ⟨rfl, rfl, rfl⟩
  generalize hq : settlesAtPq pre ((getBuilderPqRegistrations pre).map (·.builderPubkey)) quorum = q
    at queue
  have released : owe V (((pre.builderPendingPayments (by decide)).elements.toList.filter q).map
      (·.withdrawal)) = sumPositions (2 * epochSize p) (fun i =>
        if q (paymentAt pre (by decide) i) then slotWorth V pre (by decide) i else 0) := by
    have each := sum_map_range_getElem? (fun y : BuilderPendingPayment =>
      if q y then worth V y.withdrawal else 0)
      (pre.builderPendingPayments (by decide)).elements.toList
    rw [Vector.length_toList] at each
    rw [owe_filter, ← each]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simp only [slotWorth, paymentAt, Vector.getElem?_toList]
    exact getD_worth _
  have main := sum_add_le (n := 2 * epochSize p)
    (a := fun i => if q (paymentAt pre (by decide) i) then slotWorth V pre (by decide) i else 0)
    (b := opened V post (by decide)) (d := opened V pre (by decide)) fun i inside => by
      have entry := payments i inside
      simp only at entry
      have e1 : paymentAt pre (by decide) i =
        (pre.builderPendingPayments (by decide)).elements[i] := paymentAt_of_lt inside
      have e2 : paymentAt post (by decide) i =
        (post.builderPendingPayments (by decide)).elements[i] := paymentAt_of_lt inside
      rw [← e1, ← e2] at entry
      by_cases parent : parentPosition pre = some i
      · have weight := (holds i parent).1
        have no : q (paymentAt pre (by decide) i) = false := by
          cases h : q (paymentAt pre (by decide) i)
          · rfl
          rw [← hq] at h
          have := (settles_spec h).2.1
          rw [weight] at this
          exact absurd (UInt64.lt_of_lt_of_le least this) (UInt64.lt_irrefl _)
        have parent' : parentPosition post = some i := by
          simpa only [parentPosition, position] using parent
        simp [opened, parent', no]
      · have parent' : ¬ parentPosition post = some i := by
          simpa only [parentPosition, position] using parent
        simp only [opened, ite_eq_right parent, ite_eq_right parent']
        rcases entry with ⟨zero, kept⟩ | ⟨-, b, bo, kept⟩
        · simp [slotWorth, worth, kept, zero, V.zero]
        · by_cases there :
            ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains b.pubkey = true
          · rw [ite_eq_left there] at kept
            have no : q (paymentAt pre (by decide) i) = false := by
              cases h : q (paymentAt pre (by decide) i)
              · rfl
              rw [← hq] at h
              obtain ⟨-, -, b', bo', no⟩ := settles_spec h
              cases bo.symm.trans bo'
              rw [there] at no
              cases no
            simp [slotWorth, kept, no]
          · rw [ite_eq_right there] at kept
            have := worth_empty (V := V)
            simp only [slotWorth, kept, this, Nat.add_zero]
            split
            · exact Nat.le_refl _
            · exact Nat.zero_le _
  have bid : bidWorth V (post.latestExecutionPayloadBid (by decide)) =
      bidWorth V (pre.latestExecutionPayloadBid (by decide)) := by
    simp only [bidWorth, value, index]
  have total : owe V (paymentQueue post (by decide)) = owe V (paymentQueue pre (by decide)) +
      owe V (((pre.builderPendingPayments (by decide)).elements.toList.filter q).map
        (·.withdrawal)) := (congrArg (owe V) queue).trans (owe_append _ _)
  rw [book_eq, book_eq, total, released, bid]
  clear * - main
  dsimp only [epochSize] at main ⊢
  omega

private theorem book_heze {pre : BeaconState p .glamsterdam} {post : BeaconState p .hegota}
    (ok : upgradeToHeze c pre = .ok post) :
    book V post (by decide) = book V pre (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  rfl

private theorem sum_le_count {a : Nat → Nat} : ∀ {n : Nat}, (∀ i < n, a i ≤ 1) → sumPositions
    n a ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have := sum_le_count (n := n) fun i q => h i (by omega)
    have := h n (by omega)
    simp only [sumPositions, List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at *
    omega

private theorem unit_le (j : BuilderIndex) (a : Gwei) : unit.of j a ≤ 1 := by
  change (if a = 0 then 0 else 1) ≤ 1
  split <;> omega

private theorem units_eq : ∀ {l : List BuilderPendingWithdrawal}, (∀ w ∈ l, 0 < w.amount) →
    owe unit l = l.length
  | [], _ => rfl
  | w :: l, h => by
    have ih := units_eq (l := l) fun x m => h x (List.mem_cons_of_mem _ m)
    have one : worth unit w = 1 :=
      ite_eq_right (UInt64.pos_iff_ne_zero.mp (h w List.mem_cons_self))
    simp only [owe, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- The open payments at a state number at most its queue, its window and its latest bid. -/
private theorem units_le (h : ∀ w ∈ paymentQueue s g, 0 < w.amount) :
    book unit s g ≤
      (s.builderPendingWithdrawals g).data.size + 2 * p.SLOTS_PER_EPOCH.toNat + 1 := by
  have q := units_eq h
  have w : sumPositions (2 * epochSize p) (opened unit s g) ≤ 2 * epochSize p :=
    sum_le_count fun i _ => by
      simp only [opened]
      split
      · omega
      · exact unit_le _ _
  have b : bidWorth unit (s.latestExecutionPayloadBid g) ≤ 1 := unit_le _ _
  rw [book_eq, q]
  simp only [Array.length_toList]
  dsimp only [epochSize] at w ⊢
  omega
end

section
variable {preset : Preset} {fork : Fork} {state after : BeaconState preset fork}

def paidUnder (named : ValidatorIndex) (queue : List BuilderPendingWithdrawal) : Nat :=
  (queue.map fun pending => if convertBuilderIndexToValidatorIndex pending.builderIndex = named
    then pending.amount.toNat else 0).sum

private theorem paidUnder_eq_owedBy {index : BuilderIndex} :
    ∀ {queue : List BuilderPendingWithdrawal}, (∀ pending ∈ queue,
      convertBuilderIndexToValidatorIndex pending.builderIndex =
        convertBuilderIndexToValidatorIndex index →
        pending.builderIndex = index ∨ pending.amount = 0) →
    paidUnder (convertBuilderIndexToValidatorIndex index) queue = owedBy index queue
  | [], _ => rfl
  | pending :: rest, own => by
    have := paidUnder_eq_owedBy (queue := rest) fun other member =>
      own other (List.mem_cons_of_mem _ member)
    simp only [paidUnder, owedBy, List.map_cons, List.sum_cons] at this ⊢
    rw [this]
    congr 1
    by_cases same : pending.builderIndex = index
    · simp [same]
    · by_cases named : convertBuilderIndexToValidatorIndex pending.builderIndex =
          convertBuilderIndexToValidatorIndex index
      · rcases own pending List.mem_cons_self named with equal | zero
        · exact absurd equal same
        · simp [zero]
      · simp [same, named]

private theorem alias_of
    -- Premise of the helper step.
    {gloas : .glamsterdam ≤ fork}
    -- Builder debt is settled in the state.
    (holds : BuilderDebtSettled state gloas)
    -- Premise of the helper step.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40) {index : BuilderIndex}
    -- Premise of the helper step.
    (small : index.toNat < 2 ^ 40) :
    -- Resulting invariant of the helper step.
    ∀ pending ∈ (state.builderPendingWithdrawals gloas).data.toList,
      convertBuilderIndexToValidatorIndex pending.builderIndex =
        convertBuilderIndexToValidatorIndex index →
        pending.builderIndex = index ∨ pending.amount = 0 := by
  intro pending member same
  by_cases inside : pending.builderIndex.toNat < 2 ^ 40
  · exact .inl ((convertBuilderIndexToValidatorIndex_inj inside small).mp same)
  · right
    have none : builderBalance state gloas pending.builderIndex = 0 :=
      Nat.eq_zero_of_not_pos fun positive => by
        have := builderIndex_lt_of_balance_pos positive
        omega
    have covered := holds.covered pending.builderIndex
    have := amount_le_owedBy member
    unfold pendingBuilderTotal at covered
    exact UInt64.toNat_inj.mp (by simp; omega)

private theorem getBuilderWithdrawals_loop_paid {prior : Array Withdrawal} {limit : UInt64} :
    -- Track the remaining queue and accumulated withdrawals.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    ∃ read ≤ queue.length,
      result.processedCount = processed + read ∧
      result.withdrawals.size = withdrawals.size + read ∧
      ∀ named,
      withdrawnFrom result.withdrawals named = withdrawnFrom withdrawals named +
        paidUnder named (queue.take read)
  | [], _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, Nat.le_refl _, rfl, rfl, fun _ => by simp [paidUnder]⟩
  | pending :: rest, withdrawals, _, processed, _, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨0, Nat.zero_le _, rfl, rfl, fun _ => by simp [paidUnder]⟩
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      obtain ⟨read, le, count, size, paid⟩ := getBuilderWithdrawals_loop_paid rest _ _ _ loopOk
      refine ⟨read + 1, by simpa using le, by omega,
        by rw [size, Array.size_push]; omega, fun named => ?_⟩
      rw [paid, withdrawnFrom_push]
      simp only [paidUnder, List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

private theorem getValidatorsSweepWithdrawals_loop_registry {prior : Array Withdrawal}
    -- Preserve the builder registry across the validator sweep.
    {epoch : Epoch} {count limit : Nat} :
    -- Resulting invariant of the helper step.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat)
      {result : WithdrawalsPart},
    (∀ withdrawal ∈ withdrawals.toList,
      withdrawal.validatorIndex.toNat < state.validators.data.size) →
    getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next index
      processed = .ok result →
    ∀ withdrawal ∈ result.withdrawals.toList,
      withdrawal.validatorIndex.toNat < state.validators.data.size
  | 0, _, _, _, _, _, inside, computed => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact inside
  | visits + 1, withdrawals, next, index, _, _, inside, computed => by
    simp only [getValidatorsSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact inside
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨validator, validatorOk, _, _, computed⟩ := computed
    have member : index.toNat < state.validators.data.size :=
      (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp validatorOk)).1
    have append : ∀ {appended : Array Withdrawal} {following : WithdrawalIndex}
        {address : ExecutionAddress} {amount : Gwei},
        appendWithdrawal withdrawals next index address amount = .ok (appended, following) →
        ∀ withdrawal ∈ appended.toList,
          withdrawal.validatorIndex.toNat < state.validators.data.size := by
      intro appended following address amount appendedOk withdrawal listed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at listed
      rcases listed with listed | rfl
      · exact inside _ listed
      · exact member
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
      exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ (append appendedOk) rest
    · split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
        exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ (append appendedOk) rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left']
          at computed
        obtain ⟨_, _, rest⟩ := computed
        exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ inside rest

private theorem early (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (state : BeaconState preset fork) :
    getCurrentEpoch state < FAR_FUTURE_EPOCH := by
  rw [UInt64.lt_iff_toNat_lt, getCurrentEpoch_toNat]
  have := Nat.div_le_div_left (a := state.slot.toNat) two (by omega)
  have h := state.slot.toNat_lt
  have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  omega
end
section
variable {p : Preset} {f : Fork} {s t : BeaconState p f} {g : .glamsterdam ≤ f}

/-- The withdrawals of a payload move the start of the sweep of builders past those visited. -/
private theorem moves {capella : .shapella ≤ f} {e : ExpectedWithdrawals}
    (fit : (s.builders g).data.size ≤ 2 ^ 40)
    (some : 0 < (s.builders g).data.size) (ok : applyExpectedWithdrawals s capella e = .ok t) :
    (t.nextWithdrawalBuilderIndex g).toNat =
      ((s.nextWithdrawalBuilderIndex g).toNat + e.processedBuildersSweepCount.toNat) %
        (s.builders g).data.size := by
  unfold applyExpectedWithdrawals at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨a, ao, b, bo, d, dO, q, qo, last⟩ := ok
  let R (x y : BeaconState p f) := y.nextWithdrawalBuilderIndex = x.nextWithdrawalBuilderIndex ∧
    (y.builders g).data.size = (x.builders g).data.size
  have h1 : R s a := by
    unfold applyWithdrawals at ao
    rw [← Array.foldlM_toList] at ao
    refine foldlM_ok_rel R (fun _ => ⟨rfl, rfl⟩) (fun h k => ⟨k.1.trans h.1, k.2.trans h.2⟩)
      (fun x w y ok => ?_) ao
    unfold applyWithdrawal at ok
    split at ok
    · obtain ⟨b, bo, set⟩ := bind_ok_iff.mp ok
      obtain ⟨h, rfl⟩ := setBuilder_ok set
      exact ⟨rfl, by simp [BeaconState.putBuilder]⟩
    · obtain ⟨_, set⟩ := decreaseBalance_ok ok
      unfold BeaconState.setBalance at set
      split at set <;> cases set
      exact ⟨rfl, rfl⟩
  have h2 : R a b := by
    unfold updateNextWithdrawalIndex at bo
    generalize e.withdrawals.back? = o at bo
    rcases o with _ | w
    · cases bo
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, bo⟩ := bind_ok_iff.mp bo
      cases bo
      exact ⟨rfl, rfl⟩
  have h3 : t.nextWithdrawalBuilderIndex = q.nextWithdrawalBuilderIndex := by
    unfold updateNextWithdrawalValidatorIndex at last
    simp only [bind_ok_iff] at last
    obtain ⟨_, _, last⟩ := last
    split at last <;> cases last
    rfl
  rcases recordExpectedWithdrawals_ok dO with ⟨_, within, rfl⟩ | ⟨no, -⟩
  · have electra : .pectra ≤ f := Nat.le_trans (by decide) g
    simp only [g, electra, ↓reduceDIte] at qo
    unfold updateNextWithdrawalBuilderIndex at qo
    have size : (b.builders g).data.size = (s.builders g).data.size := h2.2.trans h1.2
    have start : b.nextWithdrawalBuilderIndex = s.nextWithdrawalBuilderIndex := h2.1.trans h1.1
    simp only [updatePendingPartialWithdrawals, updateBuilderPendingWithdrawals, size, start] at qo
    rw [ite_eq_right (by omega)] at qo
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at qo
    obtain ⟨n, no, rfl⟩ := qo
    rw [liftArith, mapError_ok_iff] at no
    have nn := Uint64.addChecked_ok_iff.mp no
    rw [h3]
    dsimp only
    have lt := Nat.mod_lt n.toNat some
    rw [Uint64.toNat_toUInt64 (by omega)]
    congr 1
    omega
  · exact absurd g no
end

section
variable {p : Preset} {f : Fork} {s t : BeaconState p f} {g : .glamsterdam ≤ f}

/-- What withdrawals pay for a name to an address. -/
def paidTo (l : Array Withdrawal) (n : ValidatorIndex) (a : ExecutionAddress) : Nat :=
  ((l.toList.filter fun w => w.validatorIndex = n ∧ w.address = a).map (·.amount.toNat)).sum

private theorem paidTo_append (l m : Array Withdrawal) (n : ValidatorIndex) (a : ExecutionAddress) :
    paidTo (l ++ m) n a = paidTo l n a + paidTo m n a := by
  simp [paidTo, List.filter_append]

private theorem paidTo_all {l : Array Withdrawal} {n : ValidatorIndex} {a : ExecutionAddress}
    (h : ∀ w ∈ l.toList, w.validatorIndex = n → w.address = a) :
    paidTo l n a = withdrawnFrom l n := by
  unfold paidTo withdrawnFrom
  congr 2
  refine List.filter_congr fun w m => ?_
  by_cases q : w.validatorIndex = n
  · simp [q, h w m q]
  · simp [q]

/-- The visits left before a sweep that starts at `z` reaches `i`, in a registry of size `S`. -/
def ahead (S i z : Nat) : Nat := if z ≤ i then i - z else S - z + i

private theorem ahead_step {S n i z m : Nat} (sn : n ≤ S) (hi : i < n) (hz : z < n) (hm : m ≤ n)
    (miss : ∀ j < m, (z + j) % n ≠ i) :
    (z + m) % n < n ∧ ahead S i ((z + m) % n) + m ≤ ahead S i z ∧ m < n := by
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  unfold ahead
  by_cases le : z ≤ i
  · have : ¬ i - z < m := fun h => miss (i - z) h (by
      rw [Nat.add_sub_cancel' le, Nat.mod_eq_of_lt hi])
    rw [Nat.mod_eq_of_lt (a := z + m) (by omega), ite_eq_left (by omega), ite_eq_left le]
    omega
  · have : ¬ n - z + i < m := fun h => miss (n - z + i) h (by
      rw [show z + (n - z + i) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
    rw [ite_eq_right le]
    by_cases wrap : z + m < n
    · rw [Nat.mod_eq_of_lt wrap]
      split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (a := z + m - n) (by omega)]
      split <;> omega

/-- The four parts of the withdrawals of a payload, with what the first and the third count. -/
private theorem parts {capella : .shapella ≤ f} {x : ExpectedWithdrawals}
    -- The state is at Gloas or later.
    (g : .glamsterdam ≤ f)
    -- Premise of the helper step.
    (ok : getExpectedWithdrawals s capella = .ok x) :
    -- Resulting invariant of the helper step.
    ∃ (q1 q2 q3 q4 : Array Withdrawal) (i0 i1 i2 i3 i4 : WithdrawalIndex) (n2 n4 : Nat),
      x.withdrawals = q1 ++ q2 ++ q3 ++ q4 ∧
      -- Resulting invariant of the helper step.
      getBuilderWithdrawals s g i0 #[] =
        .ok (.mk q1 i1 x.processedBuilderWithdrawalsCount.toNat) ∧
      -- Resulting invariant of the helper step.
      getPendingPartialWithdrawals s (Nat.le_trans (by decide) g) i1 q1 =
        .ok { withdrawals := q2, withdrawalIndex := i2, processedCount := n2 } ∧
      -- Resulting invariant of the helper step.
      getBuildersSweepWithdrawals s g i2 (q1 ++ q2) =
        .ok (.mk q3 i3 x.processedBuildersSweepCount.toNat) ∧
      -- Resulting invariant of the helper step.
      getValidatorsSweepWithdrawals s capella i3 (q1 ++ q2 ++ q3) =
        .ok { withdrawals := q4, withdrawalIndex := i4, processedCount := n4 } := by
  have electra : .pectra ≤ f := Nat.le_trans (by decide) g
  unfold getExpectedWithdrawals at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, liftCount_ok_iff] at ok
  obtain ⟨⟨q1, i1, n1⟩, o1, ⟨q2, i2, n2⟩, o2, ⟨q3, i3, n3⟩, o3, ⟨q4, i4, n4⟩, o4, _,
    ⟨-, rfl⟩, _, -, _, ⟨-, rfl⟩, _, -, rfl⟩ := ok
  exact ⟨q1, q2, q3, q4, _, i1, i2, i3, i4, n2, n4, rfl,
    by simpa only [g, ↓reduceDIte] using o1, by simpa only [electra, ↓reduceDIte] using o2,
    by simpa only [g, ↓reduceDIte] using o3, o4⟩

/-- The partial withdrawals of a payload take nothing from a builder. -/
private theorem partials_name {electra : .pectra ≤ f} {a : WithdrawalIndex} {prior : Array
    Withdrawal}
    {q : WithdrawalsPart} (vf : s.validators.data.size ≤ 2 ^ 40) (i : BuilderIndex)
    (ok : getPendingPartialWithdrawals s electra a prior = .ok q) :
    withdrawnFrom q.withdrawals (convertBuilderIndexToValidatorIndex i) = 0 ∧
      ∀ w ∈ q.withdrawals.toList, w.validatorIndex ≠ convertBuilderIndexToValidatorIndex i := by
  have : ∀ w ∈ q.withdrawals.toList,
      w.validatorIndex ≠ convertBuilderIndexToValidatorIndex i := by
    intro w listed
    obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp listed)
    obtain ⟨y, -, v, -, -, same, vo, -⟩ := getPendingPartialWithdrawals_pays ok k inside
    refine ne_convertBuilderIndexToValidatorIndex_of_lt ?_ i
    rw [same]
    have := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp vo)).1
    omega
  exact ⟨withdrawnFrom_eq_zero this, this⟩

/-- The sweep of validators takes nothing from a builder. -/
private theorem validators_name {capella : .shapella ≤ f} {a : WithdrawalIndex} {prior : Array
    Withdrawal}
    {q : WithdrawalsPart} (vf : s.validators.data.size ≤ 2 ^ 40) (i : BuilderIndex)
    (ok : getValidatorsSweepWithdrawals s capella a prior = .ok q) :
    withdrawnFrom q.withdrawals (convertBuilderIndexToValidatorIndex i) = 0 ∧
      ∀ w ∈ q.withdrawals.toList, w.validatorIndex ≠ convertBuilderIndexToValidatorIndex i := by
  unfold getValidatorsSweepWithdrawals at ok
  simp only [bind_ok_iff, ensure_ok_iff] at ok
  obtain ⟨_, _, ok⟩ := ok
  have registry := getValidatorsSweepWithdrawals_loop_registry _ _ _ _ _
    (fun _ absent => absurd absent (by simp)) ok
  have : ∀ w ∈ q.withdrawals.toList,
      w.validatorIndex ≠ convertBuilderIndexToValidatorIndex i :=
    fun w listed => ne_convertBuilderIndexToValidatorIndex_of_lt
      (by have := registry w listed; omega) i
  exact ⟨withdrawnFrom_eq_zero this, this⟩

/-- A payload either pays the exited builder in full or moves the sweep closer by `places`. -/
private theorem payout
    -- The state is at Capella or later.
    {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload p f)} {places S : Nat}
    -- Premise of the helper step.
    (room : places + p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
      p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- Premise of the helper step.
    (visits : places ≤ p.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat)
    -- Premise of the helper step.
    (holds : BuilderDebtSettled s g) (vf : s.validators.data.size ≤ 2 ^ 40)
    -- Premise of the helper step.
    (bf : (s.builders g).data.size ≤ 2 ^ 40) (sf : (s.builders g).data.size ≤ S)
    -- Premise of the helper step.
    (funded : ∀ q ∈ (s.builderPendingWithdrawals g).data.toList, 0 < q.amount)
    -- Premise of the helper step.
    (ok : processWithdrawals s capella payload = .ok t) {i : BuilderIndex} {b : Builder}
    -- Premise of the helper step.
    (e : getBuilder s g i = .ok b) (due : b.withdrawableEpoch ≤ getCurrentEpoch s)
    -- Premise of the helper step.
    (pos : 0 < b.balance.toNat)
    -- Premise of the helper step.
    (cursor : (s.nextWithdrawalBuilderIndex g).toNat < (s.builders g).data.size) :
    -- Resulting invariant of the helper step.
    ∃ n ≤ (s.builderPendingWithdrawals g).data.toList.length,
      (t.builderPendingWithdrawals g).data.toList =
        (s.builderPendingWithdrawals g).data.toList.drop n ∧
      -- Resulting invariant of the helper step.
      ((builderBalance t g i = 0 ∧
        withdrawnFrom (t.payloadExpectedWithdrawals g).data
          (convertBuilderIndexToValidatorIndex i) = b.balance.toNat ∧
        (∀ w ∈ (t.payloadExpectedWithdrawals g).data.toList,
          w.validatorIndex = convertBuilderIndexToValidatorIndex i →
          w.address = b.executionAddress ∨
          ∃ q ∈ (s.builderPendingWithdrawals g).data.toList, q.builderIndex = i ∧
            w.address = q.feeRecipient ∧ w.amount = q.amount) ∧
        b.balance.toNat ≤ paidTo (t.payloadExpectedWithdrawals g).data
          (convertBuilderIndexToValidatorIndex i) b.executionAddress +
            owedBy i ((s.builderPendingWithdrawals g).data.toList.take n)) ∨
      (0 < builderBalance t g i ∧ builderBalance t g i +
          owedBy i ((s.builderPendingWithdrawals g).data.toList.take n) = b.balance.toNat ∧
        (t.nextWithdrawalBuilderIndex g).toNat < (s.builders g).data.size ∧
        ahead S i.toNat (t.nextWithdrawalBuilderIndex g).toNat +
            (if isParentBlockFull s g = true then places else 0) ≤
          ahead S i.toNat (s.nextWithdrawalBuilderIndex g).toNat + n)) := by
  have bal : builderBalance s g i = b.balance.toNat := by
    unfold builderBalance
    rw [getBuilder_eq_ok_iff.mp e]
  have member := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp e)).1
  by_cases full : isParentBlockFull s g = true
  swap
  · have := processWithdrawals_of_parentEmpty (capella := capella) (payload := payload) g
      (Bool.eq_false_iff.mpr full)
    rw [this] at ok
    cases ok
    refine ⟨0, Nat.zero_le _, by simp, .inr ⟨by omega, by simp [owedBy, bal], cursor, ?_⟩⟩
    rw [ite_eq_right full]
  obtain ⟨x, xo, ap, rec⟩ := processWithdrawals_recorded g full ok
  have paid := holds.processWithdrawals_builderBalance vf bf full xo ok member
  have cur := moves (g := g) bf (by omega) ap
  have few := (getExpectedWithdrawals_bounds xo).2.2.2 g
  have electra : .pectra ≤ f := Nat.le_trans (by decide) g
  obtain ⟨q1, q2, q3, q4, _, _, _, _, _, _, _, whole, o1, o2, o3, o4⟩ := parts g xo
  have small : i.toNat < 2 ^ 40 := by omega
  -- The queue: each entry that is read takes one place.
  have from1 := getBuilderWithdrawals_pays o1
  unfold getBuilderWithdrawals at o1
  simp only [bind_ok_iff, ensure_ok_iff] at o1
  obtain ⟨L, lo, _, _, o1⟩ := o1
  rw [liftAccessor_ok, liftArith, mapError_ok_iff] at lo
  have ln : L.toNat + 1 = p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
    have := Uint64.subChecked_ok_iff.mp lo
    have one : (1 : UInt64).toNat = 1 := rfl
    omega
  obtain ⟨n, -, c1, z1, w1⟩ := getBuilderWithdrawals_loop_paid _ _ _ _ o1
  simp only [Nat.zero_add] at c1 z1 w1
  -- The partial withdrawals name validators and stay within their limit.
  have none2 := partials_name (by omega) i o2
  unfold getPendingPartialWithdrawals at o2
  simp only [bind_ok_iff, ensure_ok_iff] at o2
  obtain ⟨L2, lo2, _, lim2, o2⟩ := o2
  rw [lo2.symm.trans (liftAccessor_ok.mpr (show liftArith _ = .ok L from by
    rw [liftArith, mapError_ok_iff]; exact lo)) |> Except.ok.inj] at lim2 o2
  have z2 := partials _ _ _ _ (by simpa using lim2) o2
  -- The sweep of validators names validators.
  have none4 := validators_name (by omega) i o4
  -- The sweep of builders.
  unfold getBuildersSweepWithdrawals at o3
  simp only [bind_ok_iff, ensure_ok_iff] at o3
  obtain ⟨L3, lo3, _, _, o3⟩ := o3
  rw [lo3.symm.trans (liftAccessor_ok.mpr (show liftArith _ = .ok L from by
    rw [liftArith, mapError_ok_iff]; exact lo)) |> Except.ok.inj] at o3
  obtain ⟨m, c3, mv, z3, stop, -, reach, from3⟩ := sweep bf _ _ _ _ _ cursor o3
  simp only [Nat.zero_add] at c3 z3 stop from3 reach
  rw [c3] at cur
  have own3 : ∀ w ∈ q3.toList, w.validatorIndex = convertBuilderIndexToValidatorIndex i →
      w.address = b.executionAddress ∧ b.balance.toNat ≤
        withdrawnFrom (q1 ++ q2) (convertBuilderIndexToValidatorIndex i) +
          withdrawnFrom q3 (convertBuilderIndexToValidatorIndex i) := by
    intro w listed same
    rcases from3 w listed with none | ⟨e', b', eb', named, address, enough⟩
    · exact absurd none (by simp)
    have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp eb')).1
    obtain rfl := (convertBuilderIndexToValidatorIndex_inj (by omega) small).mp
      (named.symm.trans same)
    cases e.symm.trans eb'
    exact ⟨address, enough⟩
  have first : withdrawnFrom q1 (convertBuilderIndexToValidatorIndex i) =
      owedBy i ((s.builderPendingWithdrawals g).data.toList.take n) := by
    rw [w1]
    have empty : withdrawnFrom #[] (convertBuilderIndexToValidatorIndex i) = 0 := rfl
    rw [empty, Nat.zero_add]
    exact paidUnder_eq_owedBy fun q listed =>
      alias_of holds bf small q (List.mem_of_mem_take listed)
  have total : withdrawnFrom x.withdrawals (convertBuilderIndexToValidatorIndex i) =
      withdrawnFrom (q1 ++ q2) (convertBuilderIndexToValidatorIndex i) +
        withdrawnFrom q3 (convertBuilderIndexToValidatorIndex i) := by
    rw [whole, withdrawnFrom_append, withdrawnFrom_append, none4.1, Nat.add_zero]
  have prior : withdrawnFrom (q1 ++ q2) (convertBuilderIndexToValidatorIndex i) =
      owedBy i ((s.builderPendingWithdrawals g).data.toList.take n) := by
    rw [withdrawnFrom_append, none2.1, first, Nat.add_zero]
  rw [bal, total, prior] at paid
  rw [c1] at few
  refine ⟨n, by simpa using few, by
    rw [(applyExpectedWithdrawals_builderQueues g ap).2, c1], ?_⟩
  by_cases zero : builderBalance t g i = 0
  · refine .inl ⟨zero, ?_, ?_, ?_⟩
    · rw [rec, total, prior]; omega
    · rw [rec, whole]
      intro w listed same
      simp only [Array.toList_append, List.mem_append] at listed
      rcases listed with ((h | h) | h) | h
      · right
        obtain ⟨q, qm, named, address, amount⟩ := from1 w h
        refine ⟨q, qm, ?_, address, amount⟩
        rcases alias_of holds bf small q qm (named.symm.trans same) with h | h
        · exact h
        · exact absurd (funded q qm) (by rw [h]; exact UInt64.lt_irrefl _)
      · exact absurd same (none2.2 w h)
      · exact .inl (own3 w h same).1
      · exact absurd same (none4.2 w h)
    · rw [rec, whole, paidTo_append, paidTo_append, paidTo_all fun w m h => (own3 w m h).1]
      omega
  · have keep : withdrawnFrom q3 (convertBuilderIndexToValidatorIndex i) = 0 := by
      refine withdrawnFrom_eq_zero fun w listed same => zero ?_
      have := (own3 w listed same).2
      rw [prior] at this
      omega
    have miss : ∀ j < m, ((s.nextWithdrawalBuilderIndex g).toNat + j) %
        (s.builders g).data.size ≠ i.toNat := fun j jm at_ => zero (by
      have := reach j jm i b at_ e due
      rw [prior] at this
      omega)
    obtain ⟨a1, a2, a3⟩ := ahead_step sf member cursor (by omega) miss
    rw [cur, ite_eq_left full]
    refine .inr ⟨by omega, by omega, a1, ?_⟩
    simp only [Array.size_append] at z2 stop
    have nil : (#[] : Array Withdrawal).size = 0 := rfl
    rw [nil] at z1 z3
    omega
end

section
variable {p : Preset} {f : Fork} {c : Config} {K : SignatureChecks} {s t u : BeaconState p f}
  {g : .glamsterdam ≤ f} {i : BuilderIndex}

/-- The builder `b'` is `b`, with no less balance: the address and the due epoch stay. -/
def Same (b b' : Builder) : Prop :=
  b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = b.withdrawableEpoch ∧
    b.balance.toNat ≤ b'.balance.toNat

private theorem Same.refl (b : Builder) : Same b b := ⟨rfl, rfl, Nat.le_refl _⟩

private theorem Same.trans {a b d : Builder} (h : Same a b) (k : Same b d) : Same a d :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, Nat.le_trans h.2.2 k.2.2⟩

/-- The entry `n` of the registry, if it may withdraw a balance, stays and loses nothing. -/
def Stays (g : .glamsterdam ≤ f) (n : ℕ) (s t : BeaconState p f) : Prop :=
  t.slot = s.slot ∧ ∀ b : Builder, (s.builders g).data[n]? = some b →
    b.withdrawableEpoch ≤ getCurrentEpoch s → 0 < b.balance.toNat →
    ∃ b', (t.builders g).data[n]? = some b' ∧ Same b b'

private theorem Stays.refl (n : ℕ) (s : BeaconState p f) : Stays g n s s :=
  ⟨rfl, fun b h _ _ => ⟨b, h, .refl b⟩⟩

private theorem epoch_eq (h : t.slot = s.slot) : getCurrentEpoch t = getCurrentEpoch s := by
  unfold getCurrentEpoch; rw [h]

private theorem Stays.trans {n : ℕ} (h : Stays g n s t) (k : Stays g n t u) : Stays g n s u :=
  ⟨k.1.trans h.1, fun b e due pos => by
    obtain ⟨b1, e1, s1⟩ := h.2 b e due pos
    obtain ⟨b2, e2, s2⟩ := k.2 b1 e1 (by rw [s1.2.1, epoch_eq h.1]; exact due)
      (Nat.lt_of_lt_of_le pos s1.2.2)
    exact ⟨b2, e2, s1.trans s2⟩⟩

private theorem not_far (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {b : Builder}
    (due : b.withdrawableEpoch ≤ getCurrentEpoch s) : b.withdrawableEpoch ≠ FAR_FUTURE_EPOCH :=
  fun h => UInt64.not_le.mpr (early two s) (h ▸ due)

/-- Starting the exit of one builder leaves the others. -/
private theorem exit_other {j : BuilderIndex} {n : ℕ} (ne : j.toNat ≠ n)
    (ok : initiateBuilderExit c s g j = .ok t) : Stays g n s t := by
  simp only [initiateBuilderExit, bind_ok_iff] at ok
  obtain ⟨_, _, _, _, set⟩ := ok
  obtain ⟨h, rfl⟩ := setBuilder_ok set
  refine ⟨by simp [BeaconState.putBuilder], fun b e _ _ => ⟨b, ?_, .refl b⟩⟩
  simp only [BeaconState.putBuilder]
  rw [Array.getElem?_set_ne _ ne]
  exact e

/-- A builder deposit takes nothing from a builder that may withdraw a balance. -/
private theorem deposit {n : ℕ} {r : BuilderDepositRequest}
    (ok : processBuilderDepositRequest c K s g r = .ok t) : Stays g n s t := by
  rcases processBuilderDepositRequest_cases ok with rfl | ok
  · exact .refl _ _
  have fresh : ∀ b : Builder, (s.builders g).data[n]? = some b →
      0 < b.balance.toNat → getIndexForNewBuilder s g ≠ n := by
    intro b e pos h
    have lt := (Array.getElem?_eq_some_iff.mp e).1
    unfold getIndexForNewBuilder at h
    simp only at h
    cases q : (s.builders g).data.findIdx? (isReusableBuilder (getCurrentEpoch s)) with
    | none => rw [q] at h; simp at h; omega
    | some k =>
      rw [q] at h
      simp only [Option.getD_some] at h
      subst h
      obtain ⟨lt', re, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp q
      rw [(Array.getElem?_eq_some_iff.mp e).2] at re
      simp only [isReusableBuilder, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at re
      rw [re.2] at pos
      exact absurd pos (by simp)
  unfold applyBuilderDeposit at ok
  generalize findBuilderByPubkey s g (depositRegistryKey f r.pubkey) = found at ok
  rcases found with _ | k
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · obtain ⟨a, ao, ok⟩ := bind_ok_iff.mp ok
      have add : Stays g n s a := by
        simp only [addBuilderToRegistry, bind_ok_iff] at ao
        obtain ⟨_, _, ao⟩ := ao
        split at ao
        · cases ao
          refine ⟨rfl, fun b e _ pos => ⟨b, ?_, .refl b⟩⟩
          simp only [BeaconState.putBuilder]
          rw [Array.getElem?_set_ne _ (fresh b e pos)]
          exact e
        · cases ao
          refine ⟨rfl, fun b e _ _ => ⟨b, ?_, .refl b⟩⟩
          have lt := (Array.getElem?_eq_some_iff.mp e).1
          simp only [Array.getElem?_push]
          rw [ite_eq_right (by omega)]
          exact e
      split at ok
      · obtain ⟨j, jo, ok⟩ := bind_ok_iff.mp ok
        have ex := liftAccessor_ok.mp ok
        rw [liftAccessor_ok, liftArith, mapError_ok_iff] at jo
        have jn := (Uint64.ofNatChecked_ok_iff.mp jo).2
        refine ⟨?_, fun b e due pos => ?_⟩
        · have := (exit_other (n := j.toNat + 1) (by omega) ex).1
          exact this.trans add.1
        · exact (add.trans (exit_other (by rw [jn]; exact fresh b e pos) ex)).2 b e due pos
      · cases ok; exact add
    · cases ok; exact .refl _ _
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    dsimp only at ok
    refine ⟨?_, fun b e _ pos => ?_⟩
    · split at ok <;>
      · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
        obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
        cases ok; rfl
    · by_cases h : k.val = n
      · subst h
        have eb : (s.builders g).data[k] = b := (Array.getElem?_eq_some_iff.mp e).2
        have nz : b.balance ≠ 0 := fun z => by rw [z] at pos; exact absurd pos (by simp)
        rw [eb, ite_eq_right (by simp [nz])] at ok
        obtain ⟨w, wo, ok⟩ := bind_ok_iff.mp ok
        obtain ⟨v, vo, ok⟩ := bind_ok_iff.mp ok
        cases wo; cases ok
        rw [liftAccessor_ok, liftArith, mapError_ok_iff] at vo
        have vn := Uint64.addChecked_ok_iff.mp vo
        exact ⟨_, Array.getElem?_set_self k.isLt, rfl, rfl,
          by change b.balance.toNat ≤ v.toNat; omega⟩
      · refine ⟨b, ?_, .refl b⟩
        split at ok <;>
        · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
          obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
          cases ok
          simp only [BeaconState.putBuilder]
          rw [Array.getElem?_set_ne _ h]
          exact e

/-- A request for an exit does nothing to a builder that already may withdraw. -/
private theorem request (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {n : ℕ} {r : BuilderExitRequest}
    (ok : processBuilderExitRequest c s g r = .ok t) : Stays g n s t := by
  have all := ok
  rcases processBuilderExitRequest_cases ok with rfl | ⟨k, fo, ac, -, -, ex⟩
  · exact .refl _ _
  have small : k.val.toUInt64.toNat = k.val := by
    refine Uint64.toNat_toUInt64 (Nat.lt_of_not_le fun le => ?_)
    rw [processBuilderExitRequest_error_of_le (config := c) fo le] at all; cases all
  refine ⟨(exit_other (n := k.val.toUInt64.toNat + 1) (by omega) ex).1, fun b e due pos => ?_⟩
  by_cases h : k.val = n
  · subst h
    unfold isActiveBuilder at ac
    obtain ⟨b', eb, ac⟩ := bind_ok_iff.mp ac
    rw [getBuilder_eq_ok_iff, small, e] at eb
    cases eb
    simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, beq_iff_eq] at ac
    exact absurd ac.2 (not_far two due)
  · exact (exit_other (by omega) ex).2 b e due pos

/-- The payload of the parent takes nothing from a builder that may withdraw a balance. -/
private theorem parent (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {B : BeaconBlockBody p f} {n : ℕ}
    (ok : processParentExecutionPayload c K s g B = .ok t) : Stays g n s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, s1, _, _, s2, s3, s4, _, _, s5, _, o1, od, ow, oc, ob, ox, -, ov, -, rfl⟩
  · exact .refl _ _
  have h1 : Stays g n s s1 := ⟨by rw [settleParentPayment_eq o1], fun b e _ _ =>
    ⟨b, by rw [settleParentPayment_builders o1]; exact e, .refl b⟩⟩
  have f2 := builderFrame_validatorRequests od ow oc
  have h2 : Stays g n s1 s2 := ⟨f2.slot, fun b e _ _ =>
    ⟨b, by rw [f2.builders]; exact e, .refl b⟩⟩
  have f5 := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest ov
  have h3 : Stays g n s2 s3 := foldlM_ok_rel (Stays g n) (Stays.refl n) Stays.trans
    (fun _ _ _ ok => deposit ok) ob
  have h4 : Stays g n s3 s4 := foldlM_ok_rel (Stays g n) (Stays.refl n) Stays.trans
    (fun _ _ _ ok => request two ok) ox
  exact h1.trans (h2.trans (h3.trans (h4.trans ⟨f5.slot, fun b e _ _ =>
    ⟨b, by change (s5.builders g).data[n]? = _; rw [f5.builders]; exact e, .refl b⟩⟩)))

/-- The payment of the parent queues only withdrawals with an amount. -/
private theorem funded_parent {B : BeaconBlockBody p f}
    (ok : processParentExecutionPayload c K s g B = .ok t)
    (h : ∀ q ∈ (s.builderPendingWithdrawals g).data.toList, 0 < q.amount) :
    ∀ q ∈ (t.builderPendingWithdrawals g).data.toList, 0 < q.amount := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, s1, _, _, s2, s3, s4, _, _, s5, _, o1, od, ow, oc, ob, ox, -, ov, -, rfl⟩
  · exact h
  have f2 := builderFrame_validatorRequests od ow oc
  obtain ⟨-, -, f3, -⟩ := builderRequests_paymentFields ob ox
  have f5 := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest ov
  have e : (s5.builderPendingWithdrawals g).data.toList =
      (s1.builderPendingWithdrawals g).data.toList := by
    rw [f5.withdrawals]
    change (s4.builderPendingWithdrawals g).data.toList = _
    rw [f3, f2.withdrawals]
  intro q m
  change q ∈ (s5.builderPendingWithdrawals g).data.toList at m
  rw [e] at m
  unfold settleParentPayment at o1
  generalize parentPaymentPosition s = pos at o1
  rcases pos with _ | pos
  · dsimp only at o1
    by_cases v : 0 < (s.latestExecutionPayloadBid g).value
    · rw [ite_eq_left v] at o1
      cases o1
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at m
      rcases m with m | rfl
      · exact h q m
      · exact v
    · rw [ite_eq_right v] at o1
      cases o1
      exact h q m
  · obtain ⟨_, -, queue⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp o1)
    rw [queue, List.mem_append] at m
    rcases m with m | m
    · exact h q m
    · dsimp only at m
      split at m
      · rename_i v
        rw [List.mem_singleton] at m
        rw [m]
        exact v
      · cases m
end

section
variable {p : Preset} {f : Fork} {c : Config} {K : SignatureChecks} {s t : BeaconState p f}
  {g : .glamsterdam ≤ f} {i : BuilderIndex}

/-- Two states whose entries `n` of the registry differ in the balance only. -/
def Known (g : .glamsterdam ≤ f) (n : ℕ) (s t : BeaconState p f) : Prop :=
  ∀ b : Builder, (s.builders g).data[n]? = some b → ∃ b', (t.builders g).data[n]? = some b' ∧
    b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = b.withdrawableEpoch

private theorem Known.trans {n : ℕ} {u : BeaconState p f} (h : Known g n s t) (k : Known g n t u) :
    Known g n s u := fun b e => by
  obtain ⟨b1, e1, h1, h2⟩ := h b e
  obtain ⟨b2, e2, k1, k2⟩ := k b1 e1
  exact ⟨b2, e2, k1.trans h1, k2.trans h2⟩

private theorem Known.of_eq {n : ℕ} (h : t.builders = s.builders) : Known g n s t :=
  fun b e => ⟨b, by rw [h]; exact e, rfl, rfl⟩

/-- The withdrawals of a payload change no builder but in its balance. -/
private theorem known {n : ℕ} {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload p f)}
    (ok : processWithdrawals s capella payload = .ok t) : Known g n s t := by
  refine processWithdrawals_of (Known g n) (.of_eq rfl) (fun _ ap => ?_) ok
  obtain ⟨a, ao, -, bs⟩ := applyExpectedWithdrawals_balances ap
  refine Known.trans ?_ (.of_eq bs)
  unfold applyWithdrawals at ao
  rw [← Array.foldlM_toList] at ao
  refine foldlM_ok_rel (Known g n) (fun _ => .of_eq rfl) Known.trans (fun x w y ok => ?_) ao
  unfold applyWithdrawal at ok
  split at ok
  · obtain ⟨b, bo, set⟩ := bind_ok_iff.mp ok
    obtain ⟨h, rfl⟩ := setBuilder_ok set
    intro b' e
    simp only [BeaconState.putBuilder]
    by_cases q : (convertValidatorIndexToBuilderIndex w.validatorIndex).toNat = n
    · subst q
      cases (getBuilder_eq_ok_iff.mp bo).symm.trans e
      exact ⟨_, Array.getElem?_set_self h, rfl, rfl⟩
    · exact ⟨b', by rw [Array.getElem?_set_ne _ q]; exact e, rfl, rfl⟩
  · obtain ⟨_, set⟩ := decreaseBalance_ok ok
    unfold BeaconState.setBalance at set
    split at set <;> cases set
    exact .of_eq rfl

private theorem balance_eq {b : Builder} (e : getBuilder s g i = .ok b) :
    builderBalance s g i = b.balance.toNat := by
  unfold builderBalance
  rw [getBuilder_eq_ok_iff.mp e]

/-- A builder that may withdraw makes no bid with a value. -/
private theorem no_bid (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {m : SignedExecutionPayloadBid p f}
    (ok : processExecutionPayloadBid c K s g m = .ok t) {b : Builder}
    (e : getBuilder s g i = .ok b) (due : b.withdrawableEpoch ≤ getCurrentEpoch s) :
    bidWorth (debt i) m.message = 0 := by
  by_cases same : m.message.builderIndex = i
  swap
  · exact ite_eq_right same
  obtain ⟨ck, -⟩ := processExecutionPayloadBid_ok ok
  have h := (checkExecutionPayloadBid_ok_iff.mp ck).1
  unfold checkBidBuilder at h
  by_cases self : m.message.builderIndex = BUILDER_INDEX_SELF_BUILD
  · simp only [self, ite_true, ensure_ok_iff] at h
    simp only [bidWorth, h.1, Worth.zero]
  · simp only [self, ite_false] at h
    obtain ⟨active, ao, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, a, -⟩ := bind_ok_iff.mp h
    rw [ensure_ok_iff] at a
    subst a
    rw [liftAccessor_ok, same] at ao
    unfold isActiveBuilder at ao
    obtain ⟨b', eb, ac⟩ := bind_ok_iff.mp ao
    cases e.symm.trans eb
    simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, beq_iff_eq] at ac
    exact absurd ac.2 (not_far two due)

/-- Entry `i` of `s` is a due builder at address `a` whose balance less debt is at least `m - d`. -/
def Waits (g : .glamsterdam ≤ f) (i : BuilderIndex) (a : ExecutionAddress) (m d : ℕ)
    (s : BeaconState p f) : Prop :=
  ∃ b, getBuilder s g i = .ok b ∧ b.executionAddress = a ∧
    b.withdrawableEpoch ≤ getCurrentEpoch s ∧ 0 < b.balance.toNat ∧
    m + book (debt i) s g ≤ b.balance.toNat + d

/-- The block `B` pays the builder `i` all that it has left. -/
def Paid (c : Config) (K : SignatureChecks) (g : .glamsterdam ≤ f) (i : BuilderIndex)
    (a : ExecutionAddress) (m d : ℕ) (s t : BeaconState p f) (B : BeaconBlockBody p f) : Prop :=
  ∃ (u : BeaconState p f) (b : Builder), processParentExecutionPayload c K s g B = .ok u ∧
    getBuilder u g i = .ok b ∧ b.executionAddress = a ∧ 0 < b.balance.toNat ∧
    (∃ b', getBuilder t g i = .ok b' ∧ b'.balance = 0) ∧
    withdrawnFrom (t.payloadExpectedWithdrawals g).data
      (convertBuilderIndexToValidatorIndex i) = b.balance.toNat ∧
    (∀ w ∈ (t.payloadExpectedWithdrawals g).data.toList,
      w.validatorIndex = convertBuilderIndexToValidatorIndex i → w.address = a ∨
      ∃ q ∈ (u.builderPendingWithdrawals g).data.toList, q.builderIndex = i ∧
        w.address = q.feeRecipient ∧ w.amount = q.amount) ∧
    m ≤ paidTo (t.payloadExpectedWithdrawals g).data
      (convertBuilderIndexToValidatorIndex i) a + d

/-- A block whose bid builds on the payload of its parent finds the parent full. -/
private theorem full_of {B : BeaconBlock p f} {u v : BeaconState p f}
    (uo : processParentExecutionPayload c K s g B.body = .ok u)
    (vo : processBlockHeader u B = .ok v)
    (on : (B.body.signedExecutionPayloadBid g).message.parentBlockHash =
      (s.latestExecutionPayloadBid g).blockHash) : isParentBlockFull v g = true := by
  have k := payloadInputs_processParentExecutionPayload uo
  have bid : u.latestExecutionPayloadBid = s.latestExecutionPayloadBid :=
    k.latestExecutionPayloadBid
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq vo
  unfold isParentBlockFull
  dsimp only
  rw [bid]
  rcases processParentExecutionPayload_ok uo with ⟨no, -, -⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩
  · exact absurd on no
  · simp

/-- One block either pays the due builder in full or moves the sweep closer, up to one paid bid. -/
private theorem block
    -- The payment quorum is positive and each epoch has at least two slots.
    (positive : p.PaymentQuorumPositive) (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat)
    -- Premise of the helper step.
    {places S : ℕ} (room : places + p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
      p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- Premise of the helper step.
    (visits : places ≤ p.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat)
    {E : ExecutionEngine p f} {B : BeaconBlock p f} (h : PaymentFacts s g)
    -- Premise of the helper step.
    (vf : t.validators.data.size ≤ 2 ^ 40) (bf : (t.builders g).data.size ≤ 2 ^ 40)
    -- Premise of the helper step.
    (sf : (t.builders g).data.size ≤ S)
    -- Premise of the helper step.
    (cursor : (s.nextWithdrawalBuilderIndex g).toNat < (s.builders g).data.size)
    -- Premise of the helper step.
    (ok : processBlock c K E s B = .ok t) {a : ExecutionAddress} {m d : ℕ}
    (wait : Waits g i a m d s) :
    -- Resulting invariant of the helper step.
    Paid c K g i a m d s t B.body ∨ (Waits g i a m d t ∧
      -- Resulting invariant of the helper step.
      ahead S i.toNat (t.nextWithdrawalBuilderIndex g).toNat + book unit t g +
        (if (B.body.signedExecutionPayloadBid g).message.parentBlockHash =
          (s.latestExecutionPayloadBid g).blockHash then places else 0) ≤
      ahead S i.toNat (s.nextWithdrawalBuilderIndex g).toNat + book unit s g +
        bidWorth unit (B.body.signedExecutionPayloadBid g).message) := by
  obtain ⟨b, e, ad, due, pos, owes⟩ := wait
  have grow := processBlock_buildersGrow g ok
  obtain ⟨u, v, w, x, o, q, y, uo, vo, wo, bo, f1, oo, f2, gr, sz⟩ := processBlock_gloas_steps g ok
  have hf := AccountFacts.of_fresh positive h.covered.parentFresh h.covered.laterEmpty
  obtain ⟨u1, v1, w1, y1, uo1, vo1, wo1, led⟩ := account_processBlock (V := debt i) positive hf ok
  obtain ⟨u2, v2, w2, y2, uo2, vo2, wo2, led'⟩ := account_processBlock (V := unit) positive hf ok
  obtain ⟨u3, v3, w3, y3, uo3, vo3, wo3, ts, -, rec⟩ := payloadExpectedWithdrawals_processBlock g ok
  obtain ⟨u4, v4, w4, y4, uo4, vo4, wo4, st1, st2⟩ := still_block (g := g) ok
  cases uo.symm.trans uo1
  cases uo.symm.trans uo2
  cases uo.symm.trans uo3
  cases uo.symm.trans uo4
  cases vo.symm.trans vo1
  cases vo.symm.trans vo2
  cases vo.symm.trans vo3
  cases vo.symm.trans vo4
  have one : ∀ {y y'} {w w' : BeaconState p f},
      processWithdrawals v (Nat.le_trans (by decide) g) y = .ok w →
      processWithdrawals v (Nat.le_trans (by decide) g) y' = .ok w' → w' = w := by
    intro y y' w w' wo wo'
    unfold processWithdrawals at wo wo'
    rw [dite_eq_left g] at wo wo'
    exact Except.ok.inj (wo'.symm.trans wo)
  obtain rfl := one wo wo1
  obtain rfl := one wo wo2
  obtain rfl := one wo wo3
  obtain rfl := one wo wo4
  obtain ⟨sl, stay⟩ := parent (n := i.toNat) two uo
  obtain ⟨b1, e1, k1, k2, k3⟩ := stay b (getBuilder_eq_ok_iff.mp e) due pos
  have hv : v.builders = u.builders ∧ v.slot = u.slot ∧
      v.builderPendingWithdrawals = u.builderPendingWithdrawals := by
    obtain ⟨_, _, e⟩ := processBlockHeader_eq vo
    rw [e]
    exact ⟨rfl, rfl, rfl⟩
  have ht : t.builders = w4.builders := by
    rw [f2.builders, processOperations_builders g oo, f1.builders,
      processExecutionPayloadBid_builders g bo]
  have ev : getBuilder v g i = .ok b1 := getBuilder_eq_ok_iff.mpr (by rw [hv.1]; exact e1)
  have ep : getCurrentEpoch v = getCurrentEpoch s := epoch_eq (hv.2.1.trans sl)
  have wv : w4.slot = v.slot := (payloadInputs_processWithdrawals wo).slot
  have tv : t.slot = s.slot := ts.trans (wv.trans (hv.2.1.trans sl))
  have due1 : b1.withdrawableEpoch ≤ getCurrentEpoch v := by rw [k2, ep]; exact due
  have sizes : (v.builders g).data.size = (t.builders g).data.size := sz
  have cv : (v.nextWithdrawalBuilderIndex g).toNat = (s.nextWithdrawalBuilderIndex g).toNat := by
    rw [st1]
  have ct : t.nextWithdrawalBuilderIndex = w4.nextWithdrawalBuilderIndex := st2
  have funded : ∀ q ∈ (v.builderPendingWithdrawals g).data.toList, 0 < q.amount := by
    rw [hv.2.2]
    exact funded_parent uo h.queued
  obtain ⟨n, le, qn, res⟩ := payout (S := S) room visits (h.covered.headed uo vo).1
    (Nat.le_trans gr vf) (by omega) (by omega) funded wo ev due1 (by omega) (by omega)
  have ew : builderBalance t g i = builderBalance w4 g i := by unfold builderBalance; rw [ht]
  have key := led n qn
  have key' := led' n qn
  obtain ⟨b2, e2, r1, r2⟩ := known (g := g) wo b1 (getBuilder_eq_ok_iff.mp ev)
  have e2' : getBuilder w4 g i = .ok b2 := getBuilder_eq_ok_iff.mpr e2
  rw [no_bid two bo e2' (by rw [r2, epoch_eq wv]; exact due1), owe_debt] at key
  have reads : owe unit ((paymentQueue v g).take n) = n := by
    rw [units_eq fun q m => funded q (List.mem_of_mem_take m), List.length_take]
    exact Nat.min_eq_left le
  rw [reads] at key'
  rcases res with ⟨r3, r4, r5, r6⟩ | ⟨r3, r4, -, r5⟩
  · left
    refine ⟨u, b1, uo, getBuilder_eq_ok_iff.mpr e1, k1.trans ad, by omega,
      ⟨b2, getBuilder_eq_ok_iff.mpr (by rw [ht]; exact e2), UInt64.toNat_inj.mp (by
        rw [← balance_eq e2', r3]; rfl)⟩,
      by rw [rec]; exact r4, ?_, ?_⟩
    · rw [rec, ← hv.2.2, ← ad, ← k1]
      exact r5
    · rw [rec, ← ad, ← k1]
      dsimp only [paymentQueue] at key
      omega
  · right
    have bal := balance_eq e2'
    refine ⟨⟨b2, getBuilder_eq_ok_iff.mpr (by rw [ht]; exact e2), r1.trans (k1.trans ad),
      ?_, by omega, ?_⟩, ?_⟩
    · rw [r2, k2, epoch_eq tv]
      exact due
    · dsimp only [paymentQueue] at key
      omega
    · rw [ct]
      rw [cv] at r5
      by_cases on : (B.body.signedExecutionPayloadBid g).message.parentBlockHash =
          (s.latestExecutionPayloadBid g).blockHash
      · rw [ite_eq_left (full_of uo vo on)] at r5
        rw [ite_eq_left on]
        omega
      · rw [ite_eq_right on]
        omega
end

section
variable {p : Preset} {c : Config} {K : SignatureChecks} {i : BuilderIndex}

/-- The builder still waits, and the sweep and the open payments leave at most `N` to do. -/
def Track (S : ℕ) (i : BuilderIndex) (a : ExecutionAddress) (m d N : ℕ)
    (y : ForkedBeaconState p) : Prop :=
  ∀ g : .glamsterdam ≤ y.fork, Waits g i a m d y.state ∧
    ahead S i.toNat (y.state.nextWithdrawalBuilderIndex g).toNat + book unit y.state g ≤ N

private theorem waits_of {f f' : Fork} {g : .glamsterdam ≤ f} {g' : .glamsterdam ≤ f'}
    {s : BeaconState p f} {t : BeaconState p f'} {a : ExecutionAddress} {m d : ℕ}
    (h : Waits g i a m d s) (sl : getCurrentEpoch s ≤ getCurrentEpoch t)
    (e : ∀ b, getBuilder s g i = .ok b → ∃ b', getBuilder t g' i = .ok b' ∧
      b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch ≤ b.withdrawableEpoch ∧
      b'.balance = b.balance)
    (o : book (debt i) t g' ≤ book (debt i) s g) : Waits g' i a m d t := by
  obtain ⟨b, eb, ad, due, pos, owes⟩ := h
  obtain ⟨b', eb', h1, h2, h3⟩ := e b eb
  exact ⟨b', eb', h1.trans ad, UInt64.le_trans h2 (UInt64.le_trans due sl), by rw [h3]; exact pos,
    by rw [h3]; omega⟩

private theorem due_min (a b : Epoch) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  split
  · exact UInt64.le_refl _
  · rename_i h
    exact UInt64.le_of_lt (UInt64.not_le.mp h)

/-- One slot at one fork. -/
private theorem slot {f : Fork} {g : .glamsterdam ≤ f} {s t : BeaconState p f} {S m d : ℕ}
    {a : ExecutionAddress} (positive : p.PaymentQuorumPositive) (h : ParentPaymentFresh s g)
    (ok : advanceSlot c K s = .ok t) (w : Waits g i a m d s) :
    Waits g i a m d t ∧
      ahead S i.toNat (t.nextWithdrawalBuilderIndex g).toNat + book unit t g ≤
        ahead S i.toNat (s.nextWithdrawalBuilderIndex g).toNat + book unit s g := by
  have facts := parentFacts_of_fresh h
  have still : t.nextWithdrawalBuilderIndex = s.nextWithdrawalBuilderIndex :=
    still_slot (Nat.le_trans (by decide) g) ok
  refine ⟨waits_of w ?_ (fun b e => ⟨b, ?_, rfl, UInt64.le_refl _, rfl⟩)
    (account_advanceSlot positive facts ok).2, ?_⟩
  · obtain ⟨run, rfl⟩ := advanceSlot_steps ok
    have n := run.next_toNat
    rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact Nat.div_le_div_right (by change _ ≤ run.next.toNat; omega)
  · rw [getBuilder_eq_ok_iff, advanceSlot_builders g ok]
    exact getBuilder_eq_ok_iff.mp e
  · rw [still]
    exact Nat.add_le_add_left (account_advanceSlot positive facts ok).2 _

/-- The upgrades due at a slot. -/
private theorem upgrades {a : ExecutionAddress} {S m d N : ℕ} {x y : ForkedBeaconState p}
    (positive : p.PaymentQuorumPositive) (gx : .glamsterdam ≤ x.fork) (facts : ForkedPaymentFacts x)
    (h : Track S i a m d N x) (ok : processUpgrades c K x = .ok y) : Track S i a m d N y := by
  refine (processUpgrades_induction (config := c) (checks := K) (property := fun z =>
    x.fork ≤ z.fork ∧ ForkedPaymentFacts z ∧ Track S i a m d N z)
    (fun {u v} hyp nx => ?_) ⟨Nat.le_refl _, facts, h⟩ ok).2.2
  obtain ⟨le, fu, hu⟩ := hyp
  refine ⟨Nat.le_trans le (Nat.le_of_lt v.property), upgradeNext_paymentFacts positive fu nx, ?_⟩
  obtain ⟨f, u⟩ := u
  have gu := Nat.le_trans gx le
  cases f
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nx
    obtain ⟨w, wo, rfl⟩ := nx
    intro g
    obtain ⟨h1, h2⟩ := hu gu
    have e1 := book_heze (V := unit) wo
    have e2 := book_heze (V := debt i) wo
    obtain rfl := upgradeToHeze_ok_iff.mp wo
    exact ⟨waits_of h1 (UInt64.le_refl _) (fun b e => ⟨b, e, rfl, UInt64.le_refl _, rfl⟩)
      (Nat.le_of_eq e2), Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq e1) _) h2⟩
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nx
    obtain ⟨w, wo, rfl⟩ := nx
    intro g
    obtain ⟨h1, h2⟩ := hu gu
    have pf := parentFacts_of_fresh (fu gu).covered.parentFresh
    have e1 := book_pq (V := unit) positive pf wo
    have e2 := book_pq (V := debt i) positive pf wo
    have same : w.slot = u.slot ∧ w.nextWithdrawalBuilderIndex g =
        u.nextWithdrawalBuilderIndex gu := by
      obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp wo
      exact ⟨rfl, rfl⟩
    refine ⟨waits_of h1 ?_ (fun b e => ?_) e2, ?_⟩
    · unfold getCurrentEpoch
      dsimp only
      rw [same.1]
      exact UInt64.le_refl _
    · obtain ⟨sz, each⟩ := upgradeToPq_builders wo
      obtain ⟨lt, eb⟩ := Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp e)
      have en := each ⟨i.toNat, lt⟩
      dsimp only [Fin.getElem_fin] at en eb
      rw [eb] at en
      generalize hs : Array.findRev? _ _ = sel at en
      cases sel with
      | some r => exact ⟨_, getBuilder_eq_ok_iff.mpr en, rfl, UInt64.le_refl _, rfl⟩
      | none => exact ⟨_, getBuilder_eq_ok_iff.mpr en, rfl, due_min _ _, rfl⟩
    · dsimp only
      rw [same.2]
      exact Nat.le_trans (Nat.add_le_add_left e1 _) h2
  case provisional => simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at nx
  case pq => simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at nx
  all_goals exact absurd gu (by dsimp only; decide)

/-- For each block of a run from Gloas on, whether its bid builds on the payload of its parent. -/
abbrev fulls {x y : ForkedBeaconState p} (run : Run c K x y) : List ℕ :=
  run.stepList fun st => st.casesOn (fun _ => []) fun {f s _} _ signed _ _ =>
    if h : .glamsterdam ≤ f then
      [if (signed.message.body.signedExecutionPayloadBid h).message.parentBlockHash =
        (s.latestExecutionPayloadBid h).blockHash then 1 else 0] else []

/-- For each block of a run from Gloas on, whether its bid has a value. -/
abbrev valued {x y : ForkedBeaconState p} (run : Run c K x y) : List ℕ :=
  run.stepList fun st => st.casesOn (fun _ => []) fun {f _ _} _ signed _ _ =>
    if h : .glamsterdam ≤ f then
      [if (signed.message.body.signedExecutionPayloadBid h).message.value = 0 then 0 else 1]
    else []

private theorem walk
    -- The payment quorum is positive and each epoch has at least two slots.
    (positive : p.PaymentQuorumPositive) (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat)
    -- Premise of the helper step.
    {places S : ℕ} (room : places + p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
      p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- Premise of the helper step.
    (visits : places ≤ p.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat)
    {o x y : ForkedBeaconState p} (genesis : Genesis c K o) (before : Run c K o x)
    -- Premise of the helper step.
    (run : Run c K x y) (gx : .glamsterdam ≤ x.fork)
    (fx : ForkedPaymentFacts x) {a : ExecutionAddress} {m d N : ℕ} (h : Track S i a m d N x)
    -- Premise of the helper step.
    (vf : y.state.validators.data.size ≤ 2 ^ 40)
    -- Premise of the helper step.
    (bf : ∀ g : .glamsterdam ≤ y.fork, (y.state.builders g).data.size ≤ 2 ^ 40)
    -- Premise of the helper step.
    (sf : ∀ g : .glamsterdam ≤ y.fork, (y.state.builders g).data.size ≤ S) :
    -- Resulting invariant of the helper step.
    ForkedPaymentFacts y ∧
    -- Resulting invariant of the helper step.
    ((∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState p f) (E : ExecutionEngine p f)
      (B : SignedBeaconBlock p f) (due : upgradeDue c ⟨f, s⟩ = false)
      (ok : applySignedBlock c K E s B true = .ok t),
      run.Contains (.block E B due ok) ∧ Paid c K h i a m d s t B.message.body) ∨
    ∃ N', Track S i a m d N' y ∧ N' + places * (fulls run).sum ≤ N + (valued run).sum) := by
  induction run with
  | nil => exact ⟨fx, .inr ⟨N, h, by simp [fulls, valued, Run.stepList]⟩⟩
  | @snoc z y pre st ih =>
    have cs := st.chainStep
    have gz : .glamsterdam ≤ z.fork := Nat.le_trans gx (fork_le_of_chainSteps pre.chainSteps)
    have gy : .glamsterdam ≤ y.fork := Nat.le_trans gz cs.fork_le
    obtain ⟨fz, G⟩ := ih (Nat.le_trans cs.registryGrows vf)
      (fun g => Nat.le_trans (cs.buildersGrowAcross g _) (bf gy))
      (fun g => Nat.le_trans (cs.buildersGrowAcross g _) (sf gy))
    have fy := fz.chainStep positive two cs (fun _ => vf) bf
    refine ⟨fy, ?_⟩
    rcases G with ⟨f, h, s, t, E, B, due, ok, q, r⟩ | ⟨N', tr, le⟩
    · exact .inl ⟨f, h, s, t, E, B, due, ok, .earlier q st, r⟩
    cases st with
    | slot ok =>
      obtain ⟨s, so, up⟩ := bind_ok_iff.mp ok
      have ts : Track S i a m d N' ⟨z.fork, s⟩ := fun g => by
        obtain ⟨w, n⟩ := tr g
        obtain ⟨r1, r2⟩ := slot (S := S) positive (fz g).covered.parentFresh so w
        exact ⟨r1, Nat.le_trans r2 n⟩
      refine .inr ⟨N', upgrades (x := ⟨z.fork, s⟩) positive gz
        (fun g => (fz g).advanceSlot positive so) ts up, ?_⟩
      simpa [fulls, valued, Run.stepList] using le
    | @block f s t E B due ok =>
      obtain ⟨w, n⟩ := tr gz
      have po : processBlock c K E s B.message = .ok t := by
        obtain ⟨r, rfl⟩ := applySignedBlock_steps ok
        exact r.processedOk
      have cursor := reachable_builderSweepStart_lt (before.append pre) genesis gz (by
        obtain ⟨b, e, -⟩ := w
        have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp e)).1
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) this)
      rcases block (S := S) positive two room visits (fz gz) vf (bf gy) (sf gy) cursor po w with
        q | ⟨q, r⟩
      · exact .inl ⟨f, gz, s, t, E, B, due, ok, .last pre _, q⟩
      refine .inr ⟨ahead S i.toNat (t.nextWithdrawalBuilderIndex gz).toNat + book unit t gz,
        fun g => ⟨q, Nat.le_refl _⟩, ?_⟩
      have gz' : Fork.glamsterdam ≤ f := gz
      have sum : (fulls (.snoc pre (.block E B due ok))).sum = (fulls pre).sum +
          if (B.message.body.signedExecutionPayloadBid gz').message.parentBlockHash =
            (s.latestExecutionPayloadBid gz').blockHash then 1 else 0 := by
        simp [fulls, Run.stepList, gz']
      have count : (valued (.snoc pre (.block E B due ok))).sum = (valued pre).sum +
          bidWorth unit (B.message.body.signedExecutionPayloadBid gz').message := by
        simp [valued, Run.stepList, gz', unit]
      rw [sum, count, Nat.mul_add, mul_ite, Nat.mul_one, Nat.mul_zero]
      have n' : ahead S i.toNat (s.nextWithdrawalBuilderIndex gz').toNat + book unit s gz' ≤ N' := n
      have r' : ahead S i.toNat (t.nextWithdrawalBuilderIndex gz').toNat + book unit t gz' +
          (if (B.message.body.signedExecutionPayloadBid gz').message.parentBlockHash =
            (s.latestExecutionPayloadBid gz').blockHash then places else 0) ≤
          ahead S i.toNat (s.nextWithdrawalBuilderIndex gz').toNat + book unit s gz' +
            bidWorth unit (B.message.body.signedExecutionPayloadBid gz').message := r
      change ahead S i.toNat (t.nextWithdrawalBuilderIndex gz').toNat + book unit t gz' + _ ≤ _
      clear n r count
      clear vf bf sf cs
      omega
end


end BuilderExit

section
open EthLib.Base BuilderExit

/-- From Gloas through PQ, an exited builder with stake is paid out once enough full parents arrive.

The required count depends on the final builder count, open payments at the start, and paid bids. -/
public theorem Run.exitedBuilder_paid_of_fullParents {preset : Preset} {config : Config}
    {checks : SignatureChecks}
    -- The preset has a positive payment quorum and at least two slots per epoch.
    (positive : preset.PaymentQuorumPositive) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The run extends a chain that started from genesis.
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    -- The run reaches `x` from genesis and continues from `x` to `y`.
    (before : Run config checks g x) (run : Run config checks x y)
    -- Both endpoints are at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) (gloas' : .glamsterdam ≤ y.fork)
    -- Both registries stay within the 40-bit index bound.
    (validatorsFit : y.state.validators.data.size ≤ 2 ^ 40)
    -- The builder registry stays within the 40-bit index bound.
    (buildersFit : (y.state.builders gloas').data.size ≤ 2 ^ 40)
    -- The builder is registered at the start, has reached its withdrawable epoch, and holds stake.
    {i : BuilderIndex} {b : Builder} (found : getBuilder x.state gloas i = .ok b)
    -- The builder has reached its withdrawable epoch and holds a positive balance.
    (exited : b.withdrawableEpoch ≤ getCurrentEpoch x.state) (stake : 0 < b.balance)
    -- Partial withdrawals leave `places` payload slots and one sweep can visit at least as many.
    {places : ℕ} (room : places + preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
      preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- One builder sweep can visit at least `places` builders.
    (visits : places ≤ preset.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat)
    -- Enough blocks build on full parents to drain open payments, paid bids, and sweep distance.
    (enough : (y.state.builders gloas').data.size +
        (x.state.builderPendingWithdrawals gloas).data.size + 2 * preset.SLOTS_PER_EPOCH.toNat +
        (run.stepList fun step => step.casesOn (fun _ => []) fun {f _ _} _ signed _ _ =>
          if h : .glamsterdam ≤ f then
            [if (signed.message.body.signedExecutionPayloadBid h).message.value = 0 then 0 else 1]
          else []).sum <
      places * (run.stepList fun step => step.casesOn (fun _ => []) fun {f s _} _ signed _ _ =>
        if h : .glamsterdam ≤ f then
          [if (signed.message.body.signedExecutionPayloadBid h).message.parentBlockHash =
            (s.latestExecutionPayloadBid h).blockHash then 1 else 0]
        else []).sum) :
    -- Then a block of the run, from `s` to `t`, pays the builder.
    ∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
      (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (current : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t),
      run.Contains (.block engine signed current ok) ∧
      -- After the requests of the parent payload, `u`, the builder still has a balance.
      ∃ (u : BeaconState preset f) (b' : Builder),
        processParentExecutionPayload config checks s h signed.message.body = .ok u ∧
        getBuilder u h i = .ok b' ∧ b'.executionAddress = b.executionAddress ∧
        0 < b'.balance.toNat ∧
        -- The block leaves it none.
        (∃ b'', getBuilder t h i = .ok b'' ∧ b''.balance = 0) ∧
        -- The withdrawals that the next payload must carry pay out exactly that balance.
        withdrawnFrom (t.payloadExpectedWithdrawals h).data
          (convertBuilderIndexToValidatorIndex i) = b'.balance.toNat ∧
        -- Each goes to the address of the builder, or settles a queued payment of its bids.
        (∀ w ∈ (t.payloadExpectedWithdrawals h).data.toList,
          w.validatorIndex = convertBuilderIndexToValidatorIndex i →
          w.address = b.executionAddress ∨
          ∃ q ∈ (u.builderPendingWithdrawals h).data.toList, q.builderIndex = i ∧
            w.address = q.feeRecipient ∧ w.amount = q.amount) ∧
        -- Its address gets at least the balance at the start, from PQ less what it then owed.
        b.balance.toNat ≤
          (((t.payloadExpectedWithdrawals h).data.toList.filter fun w =>
            w.validatorIndex = convertBuilderIndexToValidatorIndex i ∧
              w.address = b.executionAddress).map (·.amount.toNat)).sum +
          (if x.fork < .pq then 0 else
            pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i) := by
  have cs := run.chainSteps
  have fx := before.paymentFacts positive twoSlots genesis
    (fun _ => Nat.le_trans (registryGrows_of_chainSteps cs) validatorsFit)
    (fun g => Nat.le_trans (buildersGrowAcross_of_chainSteps cs g gloas') buildersFit)
  have grow := buildersGrowAcross_of_chainSteps cs gloas gloas'
  have inside := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp found)).1
  have cursor := reachable_builderSweepStart_lt before genesis gloas (by omega)
  have owes := book_debt positive (parentFacts_of_fresh (fx gloas).covered.parentFresh) i
  have owed : pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i ≤
      (if x.fork < .pq then 0 else
        pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i) := by
    by_cases early : x.fork < .pq
    · rw [ite_eq_left early]
      exact Nat.le_of_eq ((BuilderDebtCovered.exitedClear_iff_of_lt_pq early).mp
        (fx gloas).covered.exitedClear i b (getBuilder_eq_ok_iff.mp found)
        (not_far twoSlots exited))
    · rw [ite_eq_right early]
  have start : Track (y.state.builders gloas').data.size i b.executionAddress b.balance.toNat
      (if x.fork < .pq then 0 else
        pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i)
      (ahead (y.state.builders gloas').data.size i.toNat
        (x.state.nextWithdrawalBuilderIndex gloas).toNat + book unit x.state gloas) x :=
    fun _ => ⟨⟨b, found, rfl, exited, UInt64.lt_iff_toNat_lt.mp stake, by
      rw [owes]; exact Nat.add_le_add_left owed _⟩,
      Nat.le_refl _⟩
  rcases (walk positive twoSlots room visits genesis before run gloas fx start validatorsFit
    (fun _ => buildersFit) fun _ => Nat.le_refl _).2 with
    ⟨f, h, s, t, E, B, due, ok, q, r⟩ | ⟨N, -, le⟩
  · exact ⟨f, h, s, t, E, B, due, ok, q, r⟩
  · exfalso
    have open_ := units_le (fx gloas).queued
    have near : ahead (y.state.builders gloas').data.size i.toNat
        (x.state.nextWithdrawalBuilderIndex gloas).toNat < (y.state.builders gloas').data.size := by
      unfold ahead
      split <;> omega
    change _ + places * _ ≤ _ at le
    change _ + (valued run).sum < places * (fulls run).sum at enough
    omega


end

end EthLib.Consensus
