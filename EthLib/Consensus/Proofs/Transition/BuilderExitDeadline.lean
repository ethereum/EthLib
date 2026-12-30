module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Base.Proofs.List
import EthLib.Consensus.Proofs.Transition.BuilderDebtGrowth
import EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.RegistryWrites

/-!
# Proofs: an exited builder is paid out once enough blocks build on full parents

From Gloas through PQ, a block debits all the stake of a builder past its withdrawable epoch.

Each payload pays queued builder withdrawals first, so the count of blocks covers the open payments.

[EIP-7732] adds the builders, their payments and their withdrawals.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

namespace EthLib.Consensus

namespace BuilderExit

open EthLib.Base

section
variable {p : Preset} {f : Fork} {c : Config} {K : SignatureChecks} {s t : BeaconState p f}
  {g : .glamsterdam ≤ f}

/-- The next sweep of builders starts where it did. -/
private def SweepStartKept (s t : BeaconState p f) : Prop :=
  t.nextWithdrawalBuilderIndex = s.nextWithdrawalBuilderIndex

private theorem SweepStartKept.of_writes (h : WritesRegistry s t) : SweepStartKept s t := h.keeps
    fun _ _ => rfl

private theorem sweepStartKept_laws : EpochFrameLaws (@SweepStartKept p f) where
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

/-- The operations of a block keep the start of the sweep of builders. -/
private theorem sweepStartKept_processOperations {b : BeaconBlockBody p f} {l : Slot}
    (ok : processOperations c K s b l = .ok t) : SweepStartKept s t := by
  have laws := sweepStartKept_laws (p := p) (f := f)
  obtain ⟨_, _, _, proposersOk, attestersOk, attestedOk, rest⟩ :=
    processOperations_folds_of SweepStartKept laws.refl (fun one two => laws.trans one two)
      (fun ok => .of_writes (writesRegistry_processDeposit ok))
      (fun ok => laws.processVoluntaryExit ok) (fun ok => laws.processBlsToExecutionChange ok)
      (fun ok => .of_writes (writesRegistry_processExecutionRequests ok)) ok
  have proposers := laws.foldlM (fun _ _ _ ok =>
    .of_writes (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
    proposersOk
  have attesters := laws.foldlM (fun s _ _ ok => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
    exact foldlM_ok_invariant (fun step => SweepStartKept s step.1)
      (fun step _ _ before stepOk => by
        obtain ⟨_, slashedAny⟩ := step
        obtain ⟨run, rfl⟩ := slashIfSlashable_steps stepOk
        exact laws.trans before (run.result_of slashedAny (laws.refl _) fun _ _ slashed =>
          .of_writes (writesRegistry_slashValidator slashed)))
      (show SweepStartKept s (s, false).1 from laws.refl s) folded) attestersOk
  have attested := laws.foldlM (fun s attestation _ ok => by
    by_cases altair : Fork.altair ≤ f
    · rw [processAttestation_of_altair altair] at ok
      obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
      have last : SweepStartKept run.raised run.result := by
        rw [run.result_writes]
        rfl
      have flags : ∀ (current : Bool) (participation : EpochParticipation p f),
          SweepStartKept s (setEpochParticipation s current participation) := by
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

/-- The requests of the parent payload keep the start of the sweep of builders. -/
private theorem sweepStartKept_processParentExecutionPayload {b : BeaconBlockBody p f}
    (ok : processParentExecutionPayload c K s g b = .ok t) : SweepStartKept s t := by
  have laws := sweepStartKept_laws (p := p) (f := f)
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, s1, _, _, s2, s3, s4, _, _, s5, _, o1, od, ow, oc, ob, ox, -, ov, -, rfl⟩
  · exact laws.refl _
  have h1 : SweepStartKept s s1 := by rw [settleParentPayment_eq o1]; rfl
  have h2 := laws.trans (laws.foldlM (fun _ _ _ ok =>
      .of_writes (writesRegistry_processDepositRequest ok)) od)
    (laws.trans (laws.foldlM (fun _ _ _ ok =>
      .of_writes (writesRegistry_processWithdrawalRequest ok)) ow)
    (laws.foldlM (fun _ _ _ ok =>
      .of_writes (writesRegistry_processConsolidationRequest ok)) oc))
  have h3 : SweepStartKept s2 s3 := laws.foldlM (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    rfl) ob
  have h4 : SweepStartKept s3 s4 := laws.foldlM (fun _ _ _ ok => by
    rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, exited⟩
    · exact laws.refl _
    · simp only [initiateBuilderExit, bind_ok_iff] at exited
      obtain ⟨_, _, _, _, set⟩ := exited
      obtain ⟨_, rfl⟩ := setBuilder_ok set
      rfl) ox
  have h5 := processParentVoluntaryExits_rel SweepStartKept laws.refl (fun one two => laws.trans
      one two)
    (fun ok => .of_writes (writesRegistry_processVoluntaryExitRequest ok)) ov
  exact laws.trans h1 (laws.trans h2 (laws.trans h3 (laws.trans h4 h5)))

/-- Only the withdrawals of a block move the start of the sweep of builders. -/
private theorem sweepStartKept_processBlock {E : ExecutionEngine p f} {B : BeaconBlock p f}
    (ok : processBlock c K E s B = .ok t) :
    ∃ u v w, ∃ payload, processParentExecutionPayload c K s g B.body = .ok u ∧
      processBlockHeader u B = .ok v ∧
      processWithdrawals v (Nat.le_trans (by decide) g) payload = .ok w ∧
      SweepStartKept s v ∧ SweepStartKept w t := by
  have laws := sweepStartKept_laws (p := p) (f := f)
  obtain ⟨u, v, w, d, r, e, o, y, uo, vo, wo, bo, ro, eo, es, oo, so⟩ := processBlock_gloas_ok g ok
  refine ⟨u, v, w, y, uo, vo, wo, laws.trans (sweepStartKept_processParentExecutionPayload uo) ?_,
      ?_⟩
  · obtain ⟨_, _, rfl⟩ := processBlockHeader_eq vo
    rfl
  have h1 : SweepStartKept w d := by
    obtain ⟨_, a, ao, rfl⟩ := processExecutionPayloadBid_ok bo
    by_cases paid : 0 < (B.body.signedExecutionPayloadBid g).message.value
    · obtain ⟨_, _, _, _, rfl⟩ := recordBidPayment_of_pos paid ao
      rfl
    · simp only [recordBidPayment, paid, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ao
      subst ao
      rfl
  have h2 : SweepStartKept d r := by
    obtain ⟨_, rfl⟩ := processRandao_eq ro
    rfl
  have h3 : SweepStartKept r e := by
    by_cases before : f < .hegota
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq (eo before)
      rw [← rest]
      rfl
    · rw [es (Nat.le_of_not_lt before)]
      exact laws.refl _
  have h4 : SweepStartKept o t := by
    split at so
    · exact laws.processSyncAggregate so
    · cases so
      exact laws.refl _
  exact laws.trans h1 (laws.trans h2 (laws.trans h3 (laws.trans (sweepStartKept_processOperations
      oo) h4)))

/-- A slot keeps the start of the sweep of builders. -/
private theorem sweepStartKept_advanceSlot (altair : .altair ≤ f) (ok : advanceSlot c K s = .ok t)
    : SweepStartKept s t := by
  have laws := sweepStartKept_laws (p := p) (f := f)
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have h1 : SweepStartKept s run.cached := by
    obtain ⟨_, e⟩ := processSlot_ok run.cachedOk
    rw [e]
    rfl
  refine laws.trans h1 ?_
  change SweepStartKept run.cached run.epoched
  obtain ⟨-, eo⟩ | ⟨-, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [processEpoch_of_altair altair] at eo
    obtain ⟨a, b, r, ao, bo, h2, h3⟩ := laws.processEpochAltair_paymentSplit eo
    obtain ⟨j, jo, h4⟩ := laws.epochBeforePayments_split ao
    have h5 : SweepStartKept run.cached j := by
      rw [processJustificationAndFinalization_eq jo]
      rfl
    have h6 : SweepStartKept a b := by
      split at bo
      · rw [liftAccessor_ok] at bo
        rw [processBuilderPendingPayments_eq bo]
        rfl
      · cases bo
        exact laws.refl _
    have h7 : SweepStartKept r (processParticipationFlagUpdates r altair) := rfl
    exact laws.trans h5 (laws.trans h4 (laws.trans h6 (laws.trans h2 (laws.trans h7 h3))))
  · rw [same]
    exact laws.refl _
end

section
variable {p : Preset} {f : Fork} {s : BeaconState p f} {g : .glamsterdam ≤ f}

/-- The sweep visits all builders or fills the payload, paying each due builder in full. -/
private theorem getBuildersSweepWithdrawals_loop_covers {prior : Array Withdrawal} {E : Epoch}
    {n : Nat} {lim : UInt64}
    -- The builder count fits in 40 bits.
    (fit : n ≤ 2 ^ 40) :
    -- The loop has `v` visits left from builder `i`, with the withdrawals `w` so far.
    ∀ (v : Nat) (w : Array Withdrawal) (x : WithdrawalIndex) (i : BuilderIndex) (k : Nat)
      {r : WithdrawalsPart},
    i.toNat < n →
    getBuildersSweepWithdrawals.loop s g prior E n lim v w x i k = .ok r →
    -- It visits `m` builders, at most one withdrawal each.
    ∃ m, r.processedCount = k + m ∧ m ≤ v ∧ r.withdrawals.size ≤ w.size + m ∧
      -- It visits all of them, or fills the payload.
      (m = v ∨ lim.toNat ≤ prior.size + r.withdrawals.size) ∧
      -- It only adds withdrawals.
      (∀ a, withdrawnFrom w a ≤ withdrawnFrom r.withdrawals a) ∧
      -- Each builder that it visits and that may withdraw is paid all of its balance.
      (∀ j < m, ∀ (e : BuilderIndex) (b : Builder), (i.toNat + j) % n = e.toNat →
        getBuilder s g e = .ok b → b.withdrawableEpoch ≤ E →
        b.balance.toNat ≤ withdrawnFrom prior (convertBuilderIndexToValidatorIndex e) +
          withdrawnFrom r.withdrawals (convertBuilderIndexToValidatorIndex e)) ∧
      -- Each new withdrawal pays a builder all of its balance, at its address.
      ∀ y ∈ r.withdrawals.toList, y ∈ w.toList ∨ ∃ e b, getBuilder s g e = .ok b ∧
        y.validatorIndex = convertBuilderIndexToValidatorIndex e ∧
        y.address = b.executionAddress ∧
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
    obtain ⟨b', eb', lv⟩ := getBuilderBalanceAfterWithdrawals_ok lo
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
      getBuildersSweepWithdrawals_loop_covers fit v w' x' _ (k + 1) (by rw [small]; exact lt) h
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

end

section
variable {p : Preset} {f : Fork} {c : Config} {s : BeaconState p f}
  {g : .glamsterdam ≤ f} {V : BuilderPaymentWeight}

/-- The weight of a queued withdrawal. -/
private abbrev worth (V : BuilderPaymentWeight) (withdrawal : BuilderPendingWithdrawal) :=
  V.weigh withdrawal.builderIndex withdrawal.amount

/-- The weight of a list of queued withdrawals. -/
private abbrev owe (V : BuilderPaymentWeight) (queue : List BuilderPendingWithdrawal) :=
  (queue.map (worth V)).sum

/-- The weight of a bid. -/
private abbrev bidWorth (V : BuilderPaymentWeight) (bid : ExecutionPayloadBid p f) :=
  V.weigh bid.builderIndex bid.value

/-- The weight of the pending payment at a position. -/
private abbrev slotWorth (V : BuilderPaymentWeight) (state : BeaconState p f)
    (gloas : .glamsterdam ≤ f) (position : Nat) :=
  worth V (paymentAt state gloas position).withdrawal

/-- A sum over the first positions. -/
private abbrev sumPositions (count : Nat) (value : Nat → Nat) :=
  ((List.range count).map value).sum

/-- The weight of the pending payment at a position, or zero at the payment of the parent. -/
private abbrev opened (V : BuilderPaymentWeight) (state : BeaconState p f)
    (gloas : .glamsterdam ≤ f) (position : Nat) :=
  if (parentPaymentPosition state).map UInt64.toNat = some position then 0
  else slotWorth V state gloas position

private theorem book_eq (state : BeaconState p f) (gloas : .glamsterdam ≤ f) :
    builderPaymentAccount state gloas V =
      owe V (state.builderPendingWithdrawals gloas).data.toList +
        sumPositions (2 * p.SLOTS_PER_EPOCH.toNat) (opened V state gloas) +
          bidWorth V (state.latestExecutionPayloadBid gloas) := rfl

/-- The weight that counts each amount that is not zero. -/
private def countWeight : BuilderPaymentWeight where
  weigh _ amount := if amount = 0 then 0 else 1
  weigh_zero _ := rfl

/-- The upgrade to PQ raises the weight of no open payment. -/
private theorem builderPaymentAccount_upgradeToPq_le (positive : p.PaymentQuorumPositive)
    {pre : BeaconState p .hegota} {post : BeaconState p .pq}
    (fresh : ParentPaymentFresh pre (by decide)) (ok : upgradeToPq c pre = .ok post) :
    builderPaymentAccount post (by decide) V ≤ builderPaymentAccount pre (by decide) V := by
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
  -- The settled payments weigh what their positions of the window weigh.
  have released : owe V (((pre.builderPendingPayments (by decide)).elements.toList.filter q).map
      (·.withdrawal)) = sumPositions (2 * p.SLOTS_PER_EPOCH.toNat) (fun i =>
        if q (paymentAt pre (by decide) i) then slotWorth V pre (by decide) i else 0) := by
    have each := sum_map_range_getElem? (fun y : BuilderPendingPayment =>
      if q y then worth V y.withdrawal else 0)
      (pre.builderPendingPayments (by decide)).elements.toList
    rw [Vector.length_toList] at each
    have filtered := sum_map_ite_eq_sum_filter (fun y : BuilderPendingPayment => q y = true)
      (fun y => worth V y.withdrawal) (pre.builderPendingPayments (by decide)).elements.toList
    simp only [Bool.decide_eq_true] at filtered
    rw [owe, List.map_map, Function.comp_def, ← filtered, ← each]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simp only [slotWorth, paymentAt, Vector.getElem?_toList]
    have read : ∀ o : Option BuilderPendingPayment,
        (o.map fun y => if q y then worth V y.withdrawal else 0).getD 0 =
          if q (o.getD .empty) then worth V (o.getD .empty).withdrawal else 0 := by
      intro o
      cases o <;> simp [BuilderPendingPayment.empty, V.weigh_zero]
    exact read _
  -- At each position, a settled payment and the payment left weigh at most the payment before.
  have each : ∀ i ∈ List.range (2 * p.SLOTS_PER_EPOCH.toNat),
      (if q (paymentAt pre (by decide) i) then slotWorth V pre (by decide) i else 0) +
        opened V post (by decide) i ≤ opened V pre (by decide) i := by
    intro i member
    have inside := List.mem_range.mp member
    have entry := payments i inside
    simp only at entry
    have e1 : paymentAt pre (by decide) i =
      (pre.builderPendingPayments (by decide)).elements[i] := paymentAt_of_lt inside
    have e2 : paymentAt post (by decide) i =
      (post.builderPendingPayments (by decide)).elements[i] := paymentAt_of_lt inside
    rw [← e1, ← e2] at entry
    by_cases parent : (parentPaymentPosition pre).map UInt64.toNat = some i
    · obtain ⟨parentPosition, located, rfl⟩ := Option.map_eq_some_iff.mp parent
      have weight := (fresh parentPosition located).1
      have no : q (paymentAt pre (by decide) parentPosition.toNat) = false := by
        cases h : q (paymentAt pre (by decide) parentPosition.toNat)
        · rfl
        rw [← hq] at h
        have := (settlesAtPq_spec h).2.1
        rw [weight] at this
        exact absurd (UInt64.lt_of_lt_of_le least this) (UInt64.lt_irrefl _)
      simp [opened, position, located, no]
    · have parent' : ¬ (parentPaymentPosition post).map UInt64.toNat = some i := by
        rwa [position]
      simp only [opened, ite_eq_right parent, ite_eq_right parent']
      rcases entry with ⟨zero, kept⟩ | ⟨-, b, bo, kept⟩
      · simp [slotWorth, worth, kept, zero, V.weigh_zero]
      · by_cases there :
          ((getBuilderPqRegistrations pre).map (·.builderPubkey)).contains b.pubkey = true
        · rw [ite_eq_left there] at kept
          have no : q (paymentAt pre (by decide) i) = false := by
            cases h : q (paymentAt pre (by decide) i)
            · rfl
            rw [← hq] at h
            obtain ⟨-, -, b', bo', no⟩ := settlesAtPq_spec h
            cases bo.symm.trans bo'
            rw [there] at no
            cases no
          simp [slotWorth, kept, no]
        · rw [ite_eq_right there] at kept
          simp only [slotWorth, worth, kept, BuilderPendingPayment.empty, V.weigh_zero,
            Nat.add_zero]
          split
          · exact Nat.le_refl _
          · exact Nat.zero_le _
  have main := sum_map_le_sum_map each
  rw [sum_map_add] at main
  have bid : bidWorth V (post.latestExecutionPayloadBid (by decide)) =
      bidWorth V (pre.latestExecutionPayloadBid (by decide)) := by
    simp only [bidWorth, value, index]
  have total : owe V (post.builderPendingWithdrawals (by decide)).data.toList =
      owe V (pre.builderPendingWithdrawals (by decide)).data.toList +
        owe V (((pre.builderPendingPayments (by decide)).elements.toList.filter q).map
          (·.withdrawal)) := by
    rw [queue]; simp [owe]
  rw [book_eq, book_eq, total, released, bid]
  simp only [sumPositions] at main ⊢
  omega

/-- The upgrade to Heze keeps the open payments. -/
private theorem builderPaymentAccount_upgradeToHeze {pre : BeaconState p .glamsterdam}
    {post : BeaconState p .hegota} (ok : upgradeToHeze c pre = .ok post) :
    builderPaymentAccount post (by decide) V = builderPaymentAccount pre (by decide) V := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  rfl

/-- The open payments number at most the queue, the window and the latest bid. -/
private theorem builderPaymentAccount_count_le :
    builderPaymentAccount s g countWeight ≤
      (s.builderPendingWithdrawals g).data.size + 2 * p.SLOTS_PER_EPOCH.toNat + 1 := by
  have one : ∀ j a, countWeight.weigh j a ≤ 1 := fun _ a => by
    change (if a = 0 then 0 else 1) ≤ 1
    split <;> omega
  have queued := sum_map_le (high := 1) (f := worth countWeight)
    (xs := (s.builderPendingWithdrawals g).data.toList) fun w _ => one _ _
  have window := sum_map_le (high := 1) (f := opened countWeight s g)
    (xs := List.range (2 * p.SLOTS_PER_EPOCH.toNat)) fun i _ => by
      simp only [opened]
      split
      · omega
      · exact one _ _
  have bid : bidWorth countWeight (s.latestExecutionPayloadBid g) ≤ 1 := one _ _
  rw [book_eq]
  simp only [owe, sumPositions, List.length_range, Array.length_toList] at queued window ⊢
  omega

/-- The queued withdrawals with an amount count as many as they are. -/
private theorem owe_count {queue : List BuilderPendingWithdrawal}
    (funded : ∀ w ∈ queue, 0 < w.amount) : owe countWeight queue = queue.length := by
  have low := le_sum_map (low := 1) (f := worth countWeight) (xs := queue) fun w member => by
    change 1 ≤ if w.amount = 0 then 0 else 1
    rw [ite_eq_right (UInt64.pos_iff_ne_zero.mp (funded w member))]
  have high := sum_map_le (high := 1) (f := worth countWeight) (xs := queue) fun w _ => by
    change (if w.amount = 0 then 0 else 1) ≤ 1
    split <;> omega
  simp only [owe]
  omega
end

section
variable {p : Preset} {f : Fork} {s t : BeaconState p f} {g : .glamsterdam ≤ f}

/-- The withdrawals of a payload move the start of the sweep of builders past those visited. -/
private theorem applyExpectedWithdrawals_builderSweepStart {capella : .shapella ≤ f} {e :
    ExpectedWithdrawals}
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
def paidToAddress (l : Array Withdrawal) (n : ValidatorIndex) (a : ExecutionAddress) : Nat :=
  ((l.toList.filter fun w => w.validatorIndex = n ∧ w.address = a).map (·.amount.toNat)).sum

private theorem paidToAddress_append (l m : Array Withdrawal) (n : ValidatorIndex) (a :
    ExecutionAddress) :
    paidToAddress (l ++ m) n a = paidToAddress l n a + paidToAddress m n a := by
  simp [paidToAddress, List.filter_append]

private theorem paidToAddress_of_forall {l : Array Withdrawal} {n : ValidatorIndex} {a :
    ExecutionAddress}
    (h : ∀ w ∈ l.toList, w.validatorIndex = n → w.address = a) :
    paidToAddress l n a = withdrawnFrom l n := by
  unfold paidToAddress withdrawnFrom
  congr 2
  refine List.filter_congr fun w m => ?_
  by_cases q : w.validatorIndex = n
  · simp [q, h w m q]
  · simp [q]

/-- The visits left before a sweep that starts at `z` reaches `i`, in a registry of size `S`. -/
def sweepDistance (S i z : Nat) : Nat := if z ≤ i then i - z else S - z + i

/-- A sweep of `m` visits that misses `i` brings the start `m` visits closer to it. -/
private theorem sweepDistance_step {S n i z m : Nat} (sn : n ≤ S) (hi : i < n) (hz : z < n) (hm : m
    ≤ n)
    (miss : ∀ j < m, (z + j) % n ≠ i) :
    (z + m) % n < n ∧ sweepDistance S i ((z + m) % n) + m ≤ sweepDistance S i z ∧ m < n := by
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  unfold sweepDistance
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

/-- A payload either pays the exited builder in full or moves the sweep closer by `places`. -/
private theorem processWithdrawals_pays_or_advances
    -- The state is at Capella or later.
    {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload p f)} {places S : Nat}
    -- Partial withdrawals and the reserved last place leave `places` places in a payload.
    (room : places + p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
      p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- One sweep of builders visits at least `places` builders.
    (visits : places ≤ p.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat)
    -- The debt form inside a block holds, and both registries fit in 40 bits.
    (holds : BuilderDebtSettled s g) (vf : s.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders has at most `S` entries.
    (bf : (s.builders g).data.size ≤ 2 ^ 40) (sf : (s.builders g).data.size ≤ S)
    -- Each queued builder withdrawal has an amount.
    (funded : ∀ q ∈ (s.builderPendingWithdrawals g).data.toList, 0 < q.amount)
    -- The withdrawals take `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) {i : BuilderIndex} {b : Builder}
    -- The builder `b` is at `i`.
    (e : getBuilder s g i = .ok b)
    -- The builder has reached its withdrawable epoch.
    (due : b.withdrawableEpoch ≤ getCurrentEpoch s)
    -- The builder has a balance.
    (pos : 0 < b.balance.toNat)
    -- The sweep of builders starts inside the registry.
    (cursor : (s.nextWithdrawalBuilderIndex g).toNat < (s.builders g).data.size) :
    -- The withdrawals read the first `n` queued builder withdrawals.
    ∃ n ≤ (s.builderPendingWithdrawals g).data.toList.length,
      (t.builderPendingWithdrawals g).data.toList =
        (s.builderPendingWithdrawals g).data.toList.drop n ∧
      -- They pay the builder all of its balance, or move the sweep `places` closer less `n`.
      ((builderBalance t g i = 0 ∧
        withdrawnFrom (t.payloadExpectedWithdrawals g).data
          (convertBuilderIndexToValidatorIndex i) = b.balance.toNat ∧
        (∀ w ∈ (t.payloadExpectedWithdrawals g).data.toList,
          w.validatorIndex = convertBuilderIndexToValidatorIndex i →
          w.address = b.executionAddress ∨
          ∃ q ∈ (s.builderPendingWithdrawals g).data.toList, q.builderIndex = i ∧
            w.address = q.feeRecipient ∧ w.amount = q.amount) ∧
        b.balance.toNat ≤ paidToAddress (t.payloadExpectedWithdrawals g).data
          (convertBuilderIndexToValidatorIndex i) b.executionAddress +
            owedBy i ((s.builderPendingWithdrawals g).data.toList.take n)) ∨
      (0 < builderBalance t g i ∧ builderBalance t g i +
          owedBy i ((s.builderPendingWithdrawals g).data.toList.take n) = b.balance.toNat ∧
        (t.nextWithdrawalBuilderIndex g).toNat < (s.builders g).data.size ∧
        sweepDistance S i.toNat (t.nextWithdrawalBuilderIndex g).toNat +
            (if isParentBlockFull s g = true then places else 0) ≤
          sweepDistance S i.toNat (s.nextWithdrawalBuilderIndex g).toNat + n)) := by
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
  have cur := applyExpectedWithdrawals_builderSweepStart (g := g) bf (by omega) ap
  have few := (getExpectedWithdrawals_bounds xo).2.2.2 g
  have electra : .pectra ≤ f := Nat.le_trans (by decide) g
  obtain ⟨q1, q2, q3, q4, _, _, _, _, _, _, _, _, whole, counted1, counted3, o1, -, o2, -, o3, -,
    o4⟩ := getExpectedWithdrawals_parts xo
  replace o1 := o1 g
  replace o2 := o2 electra
  replace o3 := o3 g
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
  rw [← counted1] at c1
  -- The partial withdrawals name validators and stay within their limit.
  have none2 := getPendingPartialWithdrawals_ne_builder (by omega) o2 i
  have z2 := getPendingPartialWithdrawals_size_le o2
  -- The sweep of validators names validators.
  have none4 := getValidatorsSweepWithdrawals_ne_builder (by omega) o4 i
  -- The sweep of builders.
  unfold getBuildersSweepWithdrawals at o3
  simp only [bind_ok_iff, ensure_ok_iff] at o3
  obtain ⟨L3, lo3, _, _, o3⟩ := o3
  rw [lo3.symm.trans (liftAccessor_ok.mpr (show liftArith _ = .ok L from by
    rw [liftArith, mapError_ok_iff]; exact lo)) |> Except.ok.inj] at o3
  obtain ⟨m, c3, mv, z3, stop, -, reach, from3⟩ := getBuildersSweepWithdrawals_loop_covers bf _ _ _
      _ _ cursor o3
  simp only [Nat.zero_add] at c3 z3 stop from3 reach
  rw [counted3, c3] at cur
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
      holds.alias bf small q (List.mem_of_mem_take listed)
  have total : withdrawnFrom x.withdrawals (convertBuilderIndexToValidatorIndex i) =
      withdrawnFrom (q1 ++ q2) (convertBuilderIndexToValidatorIndex i) +
        withdrawnFrom q3 (convertBuilderIndexToValidatorIndex i) := by
    rw [whole, withdrawnFrom_append, withdrawnFrom_append, withdrawnFrom_eq_zero none4,
        Nat.add_zero]
  have prior : withdrawnFrom (q1 ++ q2) (convertBuilderIndexToValidatorIndex i) =
      owedBy i ((s.builderPendingWithdrawals g).data.toList.take n) := by
    rw [withdrawnFrom_append, withdrawnFrom_eq_zero none2, first, Nat.add_zero]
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
        rcases holds.alias bf small q qm (named.symm.trans same) with h | h
        · exact h
        · exact absurd (funded q qm) (by rw [h]; exact UInt64.lt_irrefl _)
      · exact absurd same (none2 w h)
      · exact .inl (own3 w h same).1
      · exact absurd same (none4 w h)
    · rw [rec, whole, paidToAddress_append, paidToAddress_append, paidToAddress_of_forall fun w m h
        => (own3 w m h).1]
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
    obtain ⟨a1, a2, a3⟩ := sweepDistance_step sf member cursor (by omega) miss
    rw [cur, ite_eq_left full]
    refine .inr ⟨by omega, by omega, a1, ?_⟩
    simp only [Array.size_append] at stop
    have nil : (#[] : Array Withdrawal).size = 0 := rfl
    rw [nil] at z1 z3
    omega
end

section
variable {p : Preset} {f : Fork} {c : Config} {K : SignatureChecks} {s t u : BeaconState p f}
  {g : .glamsterdam ≤ f} {i : BuilderIndex}

/-- The builder `b'` is `b`, with no less balance: the address and the due epoch stay. -/
def BuilderKept (b b' : Builder) : Prop :=
  b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = b.withdrawableEpoch ∧
    b.balance.toNat ≤ b'.balance.toNat

private theorem BuilderKept.refl (b : Builder) : BuilderKept b b := ⟨rfl, rfl, Nat.le_refl _⟩

private theorem BuilderKept.trans {a b d : Builder} (h : BuilderKept a b) (k : BuilderKept b d) :
    BuilderKept a d :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, Nat.le_trans h.2.2 k.2.2⟩

/-- The entry `n` of the registry, if it may withdraw a balance, stays and loses nothing. -/
def DueBuilderKept (g : .glamsterdam ≤ f) (n : ℕ) (s t : BeaconState p f) : Prop :=
  t.slot = s.slot ∧ ∀ b : Builder, (s.builders g).data[n]? = some b →
    b.withdrawableEpoch ≤ getCurrentEpoch s → 0 < b.balance.toNat →
    ∃ b', (t.builders g).data[n]? = some b' ∧ BuilderKept b b'

private theorem DueBuilderKept.refl (n : ℕ) (s : BeaconState p f) : DueBuilderKept g n s s :=
  ⟨rfl, fun b h _ _ => ⟨b, h, .refl b⟩⟩

/-- Two states at the same slot are at the same epoch. -/
private theorem getCurrentEpoch_of_slot_eq (h : t.slot = s.slot) :
    getCurrentEpoch t = getCurrentEpoch s := by
  unfold getCurrentEpoch; rw [h]

private theorem DueBuilderKept.trans {n : ℕ} (h : DueBuilderKept g n s t) (k : DueBuilderKept g n t
    u) : DueBuilderKept g n s u :=
  ⟨k.1.trans h.1, fun b e due pos => by
    obtain ⟨b1, e1, s1⟩ := h.2 b e due pos
    obtain ⟨b2, e2, s2⟩ := k.2 b1 e1 (by rw [s1.2.1, getCurrentEpoch_of_slot_eq h.1]; exact due)
      (Nat.lt_of_lt_of_le pos s1.2.2)
    exact ⟨b2, e2, s1.trans s2⟩⟩

/-- A builder that has reached its withdrawable epoch has a withdrawable epoch. -/
private theorem withdrawableEpoch_ne_farFuture (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {b : Builder}
    (due : b.withdrawableEpoch ≤ getCurrentEpoch s) : b.withdrawableEpoch ≠ FAR_FUTURE_EPOCH :=
  fun far => getCurrentEpoch_ne_farFuture two s
    (UInt64.le_antisymm (le_farFuture _) (far ▸ due))

/-- Starting the exit of one builder leaves the others. -/
private theorem dueBuilderKept_initiateBuilderExit {j : BuilderIndex} {n : ℕ} (ne : j.toNat ≠ n)
    (ok : initiateBuilderExit c s g j = .ok t) : DueBuilderKept g n s t := by
  simp only [initiateBuilderExit, bind_ok_iff] at ok
  obtain ⟨_, _, _, _, set⟩ := ok
  obtain ⟨h, rfl⟩ := setBuilder_ok set
  refine ⟨by simp [BeaconState.putBuilder], fun b e _ _ => ⟨b, ?_, .refl b⟩⟩
  simp only [BeaconState.putBuilder]
  rw [Array.getElem?_set_ne _ ne]
  exact e

/-- A builder deposit takes nothing from a builder that may withdraw a balance. -/
private theorem dueBuilderKept_processBuilderDepositRequest {n : ℕ} {r : BuilderDepositRequest}
    (ok : processBuilderDepositRequest c K s g r = .ok t) : DueBuilderKept g n s t := by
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
      have add : DueBuilderKept g n s a := by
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
        · have := (dueBuilderKept_initiateBuilderExit (n := j.toNat + 1) (by omega) ex).1
          exact this.trans add.1
        · exact (add.trans (dueBuilderKept_initiateBuilderExit (by rw [jn]; exact fresh b e pos)
            ex)).2 b e due pos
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
private theorem dueBuilderKept_processBuilderExitRequest (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {n :
    ℕ} {r : BuilderExitRequest}
    (ok : processBuilderExitRequest c s g r = .ok t) : DueBuilderKept g n s t := by
  have all := ok
  rcases processBuilderExitRequest_cases ok with rfl | ⟨k, fo, ac, -, -, ex⟩
  · exact .refl _ _
  have small : k.val.toUInt64.toNat = k.val := by
    refine Uint64.toNat_toUInt64 (Nat.lt_of_not_le fun le => ?_)
    rw [processBuilderExitRequest_error_of_le (config := c) fo le] at all; cases all
  refine ⟨(dueBuilderKept_initiateBuilderExit (n := k.val.toUInt64.toNat + 1) (by omega) ex).1, fun
      b e due pos => ?_⟩
  by_cases h : k.val = n
  · subst h
    unfold isActiveBuilder at ac
    obtain ⟨b', eb, ac⟩ := bind_ok_iff.mp ac
    rw [getBuilder_eq_ok_iff, small, e] at eb
    cases eb
    simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, beq_iff_eq] at ac
    exact absurd ac.2 (withdrawableEpoch_ne_farFuture two due)
  · exact (dueBuilderKept_initiateBuilderExit (by omega) ex).2 b e due pos

/-- The payload of the parent takes nothing from a builder that may withdraw a balance. -/
private theorem dueBuilderKept_processParentExecutionPayload (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {B
    : BeaconBlockBody p f} {n : ℕ}
    (ok : processParentExecutionPayload c K s g B = .ok t) : DueBuilderKept g n s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, s1, _, _, s2, s3, s4, _, _, s5, _, o1, od, ow, oc, ob, ox, -, ov, -, rfl⟩
  · exact .refl _ _
  have h1 : DueBuilderKept g n s s1 := ⟨by rw [settleParentPayment_eq o1], fun b e _ _ =>
    ⟨b, by rw [settleParentPayment_builders o1]; exact e, .refl b⟩⟩
  have f2 := builderFrame_validatorRequests od ow oc
  have h2 : DueBuilderKept g n s1 s2 := ⟨f2.slot, fun b e _ _ =>
    ⟨b, by rw [f2.builders]; exact e, .refl b⟩⟩
  have f5 := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest ov
  have h3 : DueBuilderKept g n s2 s3 := foldlM_ok_rel (DueBuilderKept g n) (DueBuilderKept.refl n)
      DueBuilderKept.trans
    (fun _ _ _ ok => dueBuilderKept_processBuilderDepositRequest ok) ob
  have h4 : DueBuilderKept g n s3 s4 := foldlM_ok_rel (DueBuilderKept g n) (DueBuilderKept.refl n)
      DueBuilderKept.trans
    (fun _ _ _ ok => dueBuilderKept_processBuilderExitRequest two ok) ox
  exact h1.trans (h2.trans (h3.trans (h4.trans ⟨f5.slot, fun b e _ _ =>
    ⟨b, by change (s5.builders g).data[n]? = _; rw [f5.builders]; exact e, .refl b⟩⟩)))

/-- The payment of the parent queues only withdrawals with an amount. -/
private theorem funded_processParentExecutionPayload {B : BeaconBlockBody p f}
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
private theorem builderBalance_of_getBuilder {b : Builder} (e : getBuilder s g i = .ok b) :
    builderBalance s g i = b.balance.toNat := by
  unfold builderBalance
  rw [getBuilder_eq_ok_iff.mp e]

/-- A builder that may withdraw makes no bid with a value. -/
private theorem withdrawableBuilder_bid_owes_nothing (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {m :
    SignedExecutionPayloadBid p f}
    (ok : processExecutionPayloadBid c K s g m = .ok t) {b : Builder}
    (e : getBuilder s g i = .ok b) (due : b.withdrawableEpoch ≤ getCurrentEpoch s) :
    (BuilderPaymentWeight.debt i).weigh m.message.builderIndex m.message.value = 0 := by
  by_cases same : m.message.builderIndex = i
  swap
  · exact ite_eq_right same
  obtain ⟨ck, -⟩ := processExecutionPayloadBid_ok ok
  have h := (checkExecutionPayloadBid_ok_iff.mp ck).1
  unfold checkBidBuilder at h
  by_cases self : m.message.builderIndex = BUILDER_INDEX_SELF_BUILD
  · simp only [self, ite_true, ensure_ok_iff] at h
    simp only [h.1, BuilderPaymentWeight.weigh_zero]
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
    exact absurd ac.2 (withdrawableEpoch_ne_farFuture two due)

/-- Entry `i` of `s` is a due builder at address `a` whose balance less debt is at least `m - d`. -/
def ExitedBuilderWaits (g : .glamsterdam ≤ f) (i : BuilderIndex) (a : ExecutionAddress) (m d : ℕ)
    (s : BeaconState p f) : Prop :=
  ∃ b, getBuilder s g i = .ok b ∧ b.executionAddress = a ∧
    b.withdrawableEpoch ≤ getCurrentEpoch s ∧ 0 < b.balance.toNat ∧
    m + builderPaymentAccount s g (.debt i) ≤ b.balance.toNat + d

/-- The block `B` pays the builder `i` all that it has left. -/
def ExitedBuilderPaid (c : Config) (K : SignatureChecks) (g : .glamsterdam ≤ f) (i : BuilderIndex)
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
    m ≤ paidToAddress (t.payloadExpectedWithdrawals g).data
      (convertBuilderIndexToValidatorIndex i) a + d

/-- A block whose bid builds on the payload of its parent finds the parent full. -/
private theorem isParentBlockFull_of_bid {B : BeaconBlock p f} {u v : BeaconState p f}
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
private theorem exitedBuilder_processBlock
    -- The payment quorum is positive and each epoch has at least two slots.
    (positive : p.PaymentQuorumPositive) (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat)
    {places S : ℕ}
    -- Partial withdrawals and the reserved last place leave `places` places in a payload.
    (room : places + p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
      p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- One sweep of builders visits at least `places` builders.
    (visits : places ≤ p.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat)
    -- The payment facts hold before the block.
    {E : ExecutionEngine p f} {B : BeaconBlock p f} (h : PaymentFacts s g)
    -- Both registries after the block fit in 40 bits.
    (vf : t.validators.data.size ≤ 2 ^ 40) (bf : (t.builders g).data.size ≤ 2 ^ 40)
    -- The registry of builders after the block has at most `S` entries.
    (sf : (t.builders g).data.size ≤ S)
    -- The sweep of builders starts inside the registry.
    (cursor : (s.nextWithdrawalBuilderIndex g).toNat < (s.builders g).data.size)
    -- The block takes `s` to `t`.
    (ok : processBlock c K E s B = .ok t) {a : ExecutionAddress} {m d : ℕ}
    -- The builder waits before the block.
    (wait : ExitedBuilderWaits g i a m d s) :
    -- The block pays the builder in full.
    ExitedBuilderPaid c K g i a m d s t B.body ∨
      -- Or the builder still waits, and the work left falls by `places` on a full parent.
      (ExitedBuilderWaits g i a m d t ∧
      sweepDistance S i.toNat (t.nextWithdrawalBuilderIndex g).toNat + builderPaymentAccount t g
          countWeight +
        (if (B.body.signedExecutionPayloadBid g).message.parentBlockHash =
          (s.latestExecutionPayloadBid g).blockHash then places else 0) ≤
      sweepDistance S i.toNat (s.nextWithdrawalBuilderIndex g).toNat + builderPaymentAccount s g
          countWeight +
        bidWorth countWeight (B.body.signedExecutionPayloadBid g).message) := by
  obtain ⟨b, e, ad, due, pos, owes⟩ := wait
  have grow := processBlock_buildersGrow g ok
  obtain ⟨u, v, w, x, o, q, y, uo, vo, wo, bo, f1, oo, f2, gr, sz⟩ := processBlock_gloas_steps g ok
  obtain ⟨u3, v3, w3, y3, uo3, vo3, wo3, ts, -, rec⟩ := payloadExpectedWithdrawals_processBlock g ok
  obtain ⟨u4, v4, w4, y4, uo4, vo4, wo4, st1, st2⟩ := sweepStartKept_processBlock (g := g) ok
  cases uo.symm.trans uo3
  cases uo.symm.trans uo4
  cases vo.symm.trans vo3
  cases vo.symm.trans vo4
  have one : ∀ {y y'} {w w' : BeaconState p f},
      processWithdrawals v (Nat.le_trans (by decide) g) y = .ok w →
      processWithdrawals v (Nat.le_trans (by decide) g) y' = .ok w' → w' = w := by
    intro y y' w w' wo wo'
    unfold processWithdrawals at wo wo'
    rw [dite_eq_left g] at wo wo'
    exact Except.ok.inj (wo'.symm.trans wo)
  obtain rfl := one wo wo3
  obtain rfl := one wo wo4
  obtain ⟨sl, stay⟩ := dueBuilderKept_processParentExecutionPayload (n := i.toNat) two uo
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
  have ep : getCurrentEpoch v = getCurrentEpoch s := getCurrentEpoch_of_slot_eq (hv.2.1.trans sl)
  have wv : w4.slot = v.slot := (payloadInputs_processWithdrawals wo).slot
  have tv : t.slot = s.slot := ts.trans (wv.trans (hv.2.1.trans sl))
  have due1 : b1.withdrawableEpoch ≤ getCurrentEpoch v := by rw [k2, ep]; exact due
  have sizes : (v.builders g).data.size = (t.builders g).data.size := sz
  have cv : (v.nextWithdrawalBuilderIndex g).toNat = (s.nextWithdrawalBuilderIndex g).toNat := by
    rw [st1]
  have ct : t.nextWithdrawalBuilderIndex = w4.nextWithdrawalBuilderIndex := st2
  have funded : ∀ q ∈ (v.builderPendingWithdrawals g).data.toList, 0 < q.amount := by
    rw [hv.2.2]
    exact funded_processParentExecutionPayload uo h.queued
  obtain ⟨n, le, qn, res⟩ := processWithdrawals_pays_or_advances (S := S) room visits
      (h.covered.headed uo vo).1
    (Nat.le_trans gr vf) (by omega) (by omega) funded wo ev due1 (by omega) (by omega)
  have ew : builderBalance t g i = builderBalance w4 g i := by unfold builderBalance; rw [ht]
  have key := builderPaymentAccount_add_paid_processBlock_le positive h.covered.parentFresh
    h.covered.laterEmpty ok uo vo wo qn (.debt i)
  have key' := builderPaymentAccount_add_paid_processBlock_le positive h.covered.parentFresh
    h.covered.laterEmpty ok uo vo wo qn countWeight
  obtain ⟨b2, e2', kept⟩ := getBuilder_processWithdrawals (gloas := g) wo ev
  have e2 := getBuilder_eq_ok_iff.mp e2'
  have r1 : b2.executionAddress = b1.executionAddress := congrArg (·.executionAddress) kept
  have r2 : b2.withdrawableEpoch = b1.withdrawableEpoch := congrArg (·.withdrawableEpoch) kept
  rw [withdrawableBuilder_bid_owes_nothing two bo e2'
    (by rw [r2, getCurrentEpoch_of_slot_eq wv]; exact due1)] at key
  change _ + owedBy i ((v.builderPendingWithdrawals g).data.toList.take n) ≤ _ + 0 at key
  have reads : owe countWeight ((v.builderPendingWithdrawals g).data.toList.take n) = n := by
    rw [owe_count fun q m => funded q (List.mem_of_mem_take m), List.length_take]
    exact Nat.min_eq_left le
  change builderPaymentAccount t g countWeight +
      owe countWeight ((v.builderPendingWithdrawals g).data.toList.take n) ≤
    builderPaymentAccount s g countWeight +
      bidWorth countWeight (B.body.signedExecutionPayloadBid g).message at key'
  rw [reads] at key'
  rcases res with ⟨r3, r4, r5, r6⟩ | ⟨r3, r4, -, r5⟩
  · left
    refine ⟨u, b1, uo, getBuilder_eq_ok_iff.mpr e1, k1.trans ad, by omega,
      ⟨b2, getBuilder_eq_ok_iff.mpr (by rw [ht]; exact e2), UInt64.toNat_inj.mp (by
        rw [← builderBalance_of_getBuilder e2', r3]; rfl)⟩,
      by rw [rec]; exact r4, ?_, ?_⟩
    · rw [rec, ← hv.2.2, ← ad, ← k1]
      exact r5
    · rw [rec, ← ad, ← k1]
      omega
  · right
    have bal := builderBalance_of_getBuilder e2'
    refine ⟨⟨b2, getBuilder_eq_ok_iff.mpr (by rw [ht]; exact e2), r1.trans (k1.trans ad),
      ?_, by omega, ?_⟩, ?_⟩
    · rw [r2, k2, getCurrentEpoch_of_slot_eq tv]
      exact due
    · omega
    · rw [ct]
      rw [cv] at r5
      by_cases on : (B.body.signedExecutionPayloadBid g).message.parentBlockHash =
          (s.latestExecutionPayloadBid g).blockHash
      · rw [ite_eq_left (isParentBlockFull_of_bid uo vo on)] at r5
        rw [ite_eq_left on]
        omega
      · rw [ite_eq_right on]
        omega
end

section
variable {p : Preset} {c : Config} {K : SignatureChecks} {i : BuilderIndex}

/-- The builder still waits, and the sweep and the open payments leave at most `N` to do. -/
def ExitedBuilderProgress (S : ℕ) (i : BuilderIndex) (a : ExecutionAddress) (m d N : ℕ)
    (y : ForkedBeaconState p) : Prop :=
  ∀ g : .glamsterdam ≤ y.fork, ExitedBuilderWaits g i a m d y.state ∧
    sweepDistance S i.toNat (y.state.nextWithdrawalBuilderIndex g).toNat + builderPaymentAccount
        y.state g countWeight ≤ N

/-- A step that keeps the builder and does not raise its debt keeps it waiting. -/
private theorem exitedBuilderWaits_of {f f' : Fork} {g : .glamsterdam ≤ f} {g' : .glamsterdam ≤ f'}
    {s : BeaconState p f} {t : BeaconState p f'} {a : ExecutionAddress} {m d : ℕ}
    -- The builder waits before the step, and the epoch does not go back.
    (h : ExitedBuilderWaits g i a m d s) (sl : getCurrentEpoch s ≤ getCurrentEpoch t)
    -- The step keeps the address, the balance, and at most the withdrawable epoch of the builder.
    (e : ∀ b, getBuilder s g i = .ok b → ∃ b', getBuilder t g' i = .ok b' ∧
      b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch ≤ b.withdrawableEpoch ∧
      b'.balance = b.balance)
    -- The step does not raise the debt of the builder.
    (o : builderPaymentAccount t g' (.debt i) ≤ builderPaymentAccount s g (.debt i)) :
    -- The builder still waits.
    ExitedBuilderWaits g' i a m d t := by
  obtain ⟨b, eb, ad, due, pos, owes⟩ := h
  obtain ⟨b', eb', h1, h2, h3⟩ := e b eb
  exact ⟨b', eb', h1.trans ad, UInt64.le_trans h2 (UInt64.le_trans due sl), by rw [h3]; exact pos,
    by rw [h3]; omega⟩

private theorem epoch_min_le (a b : Epoch) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  split
  · exact UInt64.le_refl _
  · rename_i h
    exact UInt64.le_of_lt (UInt64.not_le.mp h)

/-- One slot at one fork. -/
private theorem exitedBuilder_advanceSlot {f : Fork} {g : .glamsterdam ≤ f} {s t : BeaconState p f}
    {S m d : ℕ} {a : ExecutionAddress}
    -- The payment quorum is positive, and the parent payment is not yet in the window.
    (positive : p.PaymentQuorumPositive) (h : ParentPaymentFresh s g)
    -- The slot takes `s` to `t`, and the builder waits before it.
    (ok : advanceSlot c K s = .ok t) (w : ExitedBuilderWaits g i a m d s) :
    -- The builder still waits.
    ExitedBuilderWaits g i a m d t ∧
      -- The sweep distance and the count of open payments do not grow.
      sweepDistance S i.toNat (t.nextWithdrawalBuilderIndex g).toNat + builderPaymentAccount t g
          countWeight ≤
        sweepDistance S i.toNat (s.nextWithdrawalBuilderIndex g).toNat + builderPaymentAccount s g
            countWeight := by
  have still : t.nextWithdrawalBuilderIndex = s.nextWithdrawalBuilderIndex :=
    sweepStartKept_advanceSlot (Nat.le_trans (by decide) g) ok
  refine ⟨exitedBuilderWaits_of w ?_ (fun b e => ⟨b, ?_, rfl, UInt64.le_refl _, rfl⟩)
    (builderPaymentAccount_advanceSlot_le positive h ok _), ?_⟩
  · obtain ⟨run, rfl⟩ := advanceSlot_steps ok
    have n := run.next_toNat
    rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact Nat.div_le_div_right (by change _ ≤ run.next.toNat; omega)
  · rw [getBuilder_eq_ok_iff, advanceSlot_builders g ok]
    exact getBuilder_eq_ok_iff.mp e
  · rw [still]
    exact Nat.add_le_add_left (builderPaymentAccount_advanceSlot_le positive h ok _) _

/-- The exitedBuilder_processUpgrades due at a slot. -/
private theorem exitedBuilder_processUpgrades {a : ExecutionAddress} {S m d N : ℕ} {x y :
    ForkedBeaconState p}
    (positive : p.PaymentQuorumPositive) (gx : .glamsterdam ≤ x.fork) (facts : ForkedPaymentFacts x)
    (h : ExitedBuilderProgress S i a m d N x) (ok : processUpgrades c K x = .ok y) :
        ExitedBuilderProgress S i a m d N y := by
  refine (processUpgrades_induction (config := c) (checks := K) (property := fun z =>
    x.fork ≤ z.fork ∧ ForkedPaymentFacts z ∧ ExitedBuilderProgress S i a m d N z)
    (fun {u v} hyp nx => ?_) ⟨Nat.le_refl _, facts, h⟩ ok).2.2
  obtain ⟨le, fu, hu⟩ := hyp
  have fv := upgradeNext_paymentFacts positive fu nx
  refine ⟨Nat.le_trans le (Nat.le_of_lt v.property), fv, ?_⟩
  obtain ⟨f, u⟩ := u
  have gu := Nat.le_trans gx le
  cases f
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nx
    obtain ⟨w, wo, rfl⟩ := nx
    intro g
    obtain ⟨h1, h2⟩ := hu gu
    have e1 := builderPaymentAccount_upgradeToHeze (V := countWeight) wo
    have e2 := builderPaymentAccount_upgradeToHeze (V := .debt i) wo
    obtain rfl := upgradeToHeze_ok_iff.mp wo
    exact ⟨exitedBuilderWaits_of h1 (UInt64.le_refl _) (fun b e => ⟨b, e, rfl, UInt64.le_refl _,
        rfl⟩)
      (Nat.le_of_eq e2), Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq e1) _) h2⟩
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nx
    obtain ⟨w, wo, rfl⟩ := nx
    intro g
    obtain ⟨h1, h2⟩ := hu gu
    have pre := (fu gu).covered.parentFresh
    have e1 := builderPaymentAccount_upgradeToPq_le (V := countWeight) positive pre wo
    have e2 : builderPaymentAccount w g (.debt i) ≤ builderPaymentAccount u gu (.debt i) := by
      rw [builderPaymentAccount_debt positive (fv g).covered.parentFresh,
        builderPaymentAccount_debt positive pre]
      exact pendingBuilderTotal_add_lateBidValue_upgradeToPq_le positive pre wo i
    have same : w.slot = u.slot ∧ w.nextWithdrawalBuilderIndex g =
        u.nextWithdrawalBuilderIndex gu := by
      obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp wo
      exact ⟨rfl, rfl⟩
    refine ⟨exitedBuilderWaits_of h1 ?_ (fun b e => ?_) e2, ?_⟩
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
      | none => exact ⟨_, getBuilder_eq_ok_iff.mpr en, rfl, epoch_min_le _ _, rfl⟩
    · dsimp only
      rw [same.2]
      exact Nat.le_trans (Nat.add_le_add_left e1 _) h2
  case provisional => simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at nx
  case pq => simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at nx
  all_goals exact absurd gu (by dsimp only; decide)

/-- Along a run, a block pays the builder, or the work left falls by `places` per full parent. -/
private theorem exitedBuilder_paid_or_progress
    -- The payment quorum is positive and each epoch has at least two slots.
    (positive : p.PaymentQuorumPositive) (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat)
    {places S : ℕ}
    -- Partial withdrawals and the reserved last place leave `places` places in a payload.
    (room : places + p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
      p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- One sweep of builders visits at least `places` builders.
    (visits : places ≤ p.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat)
    -- The run from genesis reaches `x`.
    {o x y : ForkedBeaconState p} (genesis : Genesis c K o) (before : Run c K o x)
    -- The run goes on from `x`, at Gloas or later, to `y`.
    (run : Run c K x y) (gx : .glamsterdam ≤ x.fork)
    -- The payment facts hold at `x`.
    (fx : ForkedPaymentFacts x) {a : ExecutionAddress} {m d N : ℕ}
    -- The builder waits at `x` with at most `N` work left.
    (h : ExitedBuilderProgress S i a m d N x)
    -- The registry of validators at `y` fits in 40 bits.
    (vf : y.state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders at `y` fits in 40 bits.
    (bf : ∀ g : .glamsterdam ≤ y.fork, (y.state.builders g).data.size ≤ 2 ^ 40)
    -- The registry of builders at `y` has at most `S` entries.
    (sf : ∀ g : .glamsterdam ≤ y.fork, (y.state.builders g).data.size ≤ S) :
    -- The payment facts hold at `y`.
    ForkedPaymentFacts y ∧
    -- A block of the run pays the builder in full, or the work left falls.
    ((∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState p f) (E : ExecutionEngine p f)
      (B : SignedBeaconBlock p f) (due : upgradeDue c ⟨f, s⟩ = false)
      (ok : applySignedBlock c K E s B true = .ok t),
      run.Contains (.block E B due ok) ∧ ExitedBuilderPaid c K h i a m d s t B.message.body) ∨
    ∃ N', ExitedBuilderProgress S i a m d N' y ∧ N' + places * run.fullParentCount ≤ N +
        run.valuedBidCount) := by
  induction run with
  | nil => exact ⟨fx, .inr ⟨N, h, by simp [Run.fullParentCount, Run.valuedBidCount]⟩⟩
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
      have ts : ExitedBuilderProgress S i a m d N' ⟨z.fork, s⟩ := fun g => by
        obtain ⟨w, n⟩ := tr g
        obtain ⟨r1, r2⟩ := exitedBuilder_advanceSlot (S := S) positive (fz g).covered.parentFresh
            so w
        exact ⟨r1, Nat.le_trans r2 n⟩
      refine .inr ⟨N', exitedBuilder_processUpgrades (x := ⟨z.fork, s⟩) positive gz
        (fun g => (fz g).advanceSlot positive so) ts up, ?_⟩
      simpa [Run.fullParentCount, Run.valuedBidCount, Step.onFullParent, Step.hasValuedBid]
        using le
    | @block f s t E B due ok =>
      obtain ⟨w, n⟩ := tr gz
      have po : processBlock c K E s B.message = .ok t := by
        obtain ⟨r, rfl⟩ := applySignedBlock_steps ok
        exact r.processedOk
      have cursor := reachable_builderSweepStart_lt (before.append pre) genesis gz (by
        obtain ⟨b, e, -⟩ := w
        have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp e)).1
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) this)
      rcases exitedBuilder_processBlock (S := S) positive two room visits (fz gz) vf (bf gy) (sf
          gy) cursor po w with
        q | ⟨q, r⟩
      · exact .inl ⟨f, gz, s, t, E, B, due, ok, .last pre _, q⟩
      refine .inr ⟨sweepDistance S i.toNat (t.nextWithdrawalBuilderIndex gz).toNat +
          builderPaymentAccount t gz countWeight,
        fun g => ⟨q, Nat.le_refl _⟩, ?_⟩
      have gz' : Fork.glamsterdam ≤ f := gz
      have sum : (Run.snoc pre (.block E B due ok)).fullParentCount = pre.fullParentCount +
          if (B.message.body.signedExecutionPayloadBid gz').message.parentBlockHash =
            (s.latestExecutionPayloadBid gz').blockHash then 1 else 0 := by
        simp only [Run.fullParentCount, Step.onFullParent, gz', ↓reduceDIte]
        split <;> simp_all
      have count : (Run.snoc pre (.block E B due ok)).valuedBidCount = pre.valuedBidCount +
          bidWorth countWeight (B.message.body.signedExecutionPayloadBid gz').message := by
        simp only [Run.valuedBidCount, Step.hasValuedBid, gz', ↓reduceDIte, bidWorth, countWeight]
        split <;> simp_all
      rw [sum, count, Nat.mul_add, mul_ite, Nat.mul_one, Nat.mul_zero]
      have n' : sweepDistance S i.toNat (s.nextWithdrawalBuilderIndex gz').toNat +
          builderPaymentAccount s gz' countWeight ≤ N' := n
      have r' : sweepDistance S i.toNat (t.nextWithdrawalBuilderIndex gz').toNat +
          builderPaymentAccount t gz' countWeight +
          (if (B.message.body.signedExecutionPayloadBid gz').message.parentBlockHash =
            (s.latestExecutionPayloadBid gz').blockHash then places else 0) ≤
          sweepDistance S i.toNat (s.nextWithdrawalBuilderIndex gz').toNat + builderPaymentAccount
              s gz' countWeight +
            bidWorth countWeight (B.message.body.signedExecutionPayloadBid gz').message := r
      change sweepDistance S i.toNat (t.nextWithdrawalBuilderIndex gz').toNat +
          builderPaymentAccount t gz' countWeight + _ ≤ _
      clear n r count
      clear vf bf sf cs
      omega
end


end BuilderExit

section
open EthLib.Base BuilderExit

/-- From Gloas through PQ, enough blocks on full parents debit all the stake of an exited builder.

The withdrawals that the next payload must carry then pay it to the builder's address. -/
public theorem Run.exitedBuilder_paid_of_fullParents {preset : Preset} {config : Config}
    {checks : SignatureChecks}
    -- The preset has a positive payment quorum and at least two slots per epoch.
    (positive : preset.PaymentQuorumPositive) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The chain starts at genesis, reaches `x` and then runs from `x` to `y`.
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (before : Run config checks g x) (run : Run config checks x y)
    -- The run starts at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork)
    -- The registry of validators at the end fits the 40-bit index bound.
    (validatorsFit : y.state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders at the end has at most `builderCount` entries.
    {builderCount : ℕ} (builders : ∀ gloas : .glamsterdam ≤ y.fork,
      (y.state.builders gloas).data.size ≤ builderCount)
    -- That count fits the 40-bit index bound.
    (buildersFit : builderCount ≤ 2 ^ 40)
    -- The builder `b` is registered at the start.
    {i : BuilderIndex} {b : Builder} (found : getBuilder x.state gloas i = .ok b)
    -- It has reached its withdrawable epoch and holds a positive balance.
    (exited : b.withdrawableEpoch ≤ getCurrentEpoch x.state) (stake : 0 < b.balance)
    -- Partial withdrawals and the reserved last place leave `places` places, 7 on mainnet.
    {places : ℕ} (room : places + preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
      preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- One sweep of builders visits at least `places` builders.
    (visits : places ≤ preset.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat)
    -- `places` per block on a full parent covers the builders, queue, window and valued bids.
    (enough : builderCount + (x.state.builderPendingWithdrawals gloas).data.size +
        2 * preset.SLOTS_PER_EPOCH.toNat + run.valuedBidCount < places * run.fullParentCount) :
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
  have gloas' : .glamsterdam ≤ y.fork := Nat.le_trans gloas (fork_le_of_chainSteps cs)
  have fx := before.paymentFacts positive twoSlots genesis
    (fun _ => Nat.le_trans (registryGrows_of_chainSteps cs) validatorsFit)
    (fun g => Nat.le_trans (buildersGrowAcross_of_chainSteps cs g gloas')
      (Nat.le_trans (builders gloas') buildersFit))
  have grow := buildersGrowAcross_of_chainSteps cs gloas gloas'
  have final := builders gloas'
  have inside := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp found)).1
  have cursor := reachable_builderSweepStart_lt before genesis gloas (by omega)
  have owes := builderPaymentAccount_debt positive (fx gloas).covered.parentFresh i
  have owed : pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i ≤
      (if x.fork < .pq then 0 else
        pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i) := by
    by_cases early : x.fork < .pq
    · rw [ite_eq_left early]
      exact Nat.le_of_eq ((BuilderDebtCovered.exitedClear_iff_of_lt_pq early).mp
        (fx gloas).covered.exitedClear i b (getBuilder_eq_ok_iff.mp found)
        (withdrawableEpoch_ne_farFuture twoSlots exited))
    · rw [ite_eq_right early]
  have start : ExitedBuilderProgress builderCount i b.executionAddress b.balance.toNat
      (if x.fork < .pq then 0 else
        pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i)
      (sweepDistance builderCount i.toNat (x.state.nextWithdrawalBuilderIndex gloas).toNat +
        builderPaymentAccount x.state gloas countWeight) x :=
    fun _ => ⟨⟨b, found, rfl, exited, UInt64.lt_iff_toNat_lt.mp stake, by
      rw [owes]; exact Nat.add_le_add_left owed _⟩,
      Nat.le_refl _⟩
  rcases (exitedBuilder_paid_or_progress positive twoSlots room visits genesis before run gloas fx
      start validatorsFit
    (fun g => Nat.le_trans (builders g) buildersFit) builders).2 with
    ⟨f, h, s, t, E, B, due, ok, q, r⟩ | ⟨N, -, le⟩
  · exact ⟨f, h, s, t, E, B, due, ok, q, r⟩
  · exfalso
    have open_ := builderPaymentAccount_count_le (s := x.state) (g := gloas)
    have near : sweepDistance builderCount i.toNat (x.state.nextWithdrawalBuilderIndex gloas).toNat
        <
        builderCount := by
      unfold sweepDistance
      split <;> omega
    omega

end

end EthLib.Consensus
