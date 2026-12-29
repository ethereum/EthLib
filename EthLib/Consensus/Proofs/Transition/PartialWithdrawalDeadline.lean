module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts

/-!
# Proofs: deadline for queued pending partial withdrawals

From Electra to before Gloas, later requests cannot stall a queued partial withdrawal ([EIP-7002]).

With `i` entries ahead, it is paid or dropped within `n` blocks once due under the sweep cap.

[EIP-7002]: https://eips.ethereum.org/EIPS/eip-7002#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus


section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {f : Fork} {s : BeaconState p f}

/-- The reading never lowers the count. -/
private theorem counts {prior : Array Withdrawal} {e : Epoch} {limit : ℕ} :
    ∀ (q : List PendingPartialWithdrawal) (ws : Array Withdrawal) (n : WithdrawalIndex) (k : ℕ)
      {r : WithdrawalsPart},
    getPendingPartialWithdrawals.loop s prior e limit q ws n k = .ok r → k ≤ r.processedCount
  | [], ws, n, k, r, ok => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok; exact le_rfl
  | x :: q, ws, n, k, r, ok => by
    simp only [getPendingPartialWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok; exact le_rfl
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨v, -, b, -, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, -, ok⟩ := ok
      have := counts q _ _ _ ok
      omega
    · have := counts q _ _ _ ok
      omega

/-- The withdrawals before a later part are those that came first. -/
private theorem firsts (w more : Array Withdrawal) : (w ++ more).extract 0 w.size = w := by
  rw [Array.extract_append]
  simp

/-- The reading of the queue goes past `m` due entries unless the places run out. -/
private theorem reads {prior : Array Withdrawal} {e : Epoch} {limit : ℕ} :
    ∀ (q : List PendingPartialWithdrawal) (ws : Array Withdrawal) (n : WithdrawalIndex) (k m : ℕ)
      {r : WithdrawalsPart},
    (∀ x ∈ q.take m, x.withdrawableEpoch ≤ e) → m ≤ q.length →
    getPendingPartialWithdrawals.loop s prior e limit q ws n k = .ok r →
    k + min m (limit - (prior.size + ws.size)) ≤ r.processedCount
  | [], ws, n, k, m, r, due, le, ok => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp only [List.length_nil] at le
    simp [Nat.le_zero.mp le]
  | x :: q, ws, n, k, 0, r, due, le, ok => by
    have := counts _ _ _ _ ok
    simpa using this
  | x :: q, ws, n, k, m + 1, r, due, le, ok => by
    have dx : x.withdrawableEpoch ≤ e := due x (by simp)
    have dq : ∀ y ∈ q.take m, y.withdrawableEpoch ≤ e := fun y h => due y (by simp [h])
    have lq : m ≤ q.length := by simpa using le
    simp only [getPendingPartialWithdrawals.loop] at ok
    split at ok
    · rename_i stop
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      rcases stop with a | a
      · exact absurd a (UInt64.not_lt.mpr dx)
      · simp only; omega
    · rename_i go
      simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨v, -, b, -, ok⟩ := ok
      split at ok
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨⟨a, n'⟩, ao, ok⟩ := ok
        have h := reads q _ _ _ m dq lq ok
        simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at ao
        obtain ⟨_, _, rfl, rfl⟩ := ao
        simp only [Array.size_push] at h
        omega
      · have h := reads q _ _ _ m dq lq ok
        omega

/-- Characterizes each entry read by the partial withdrawals loop. -/
private theorem pays {prior : Array Withdrawal} {e : Epoch} {limit : ℕ} :
    -- For any queue suffix, accumulated withdrawals, index, processed count, and result:
    ∀ (q : List PendingPartialWithdrawal) (ws : Array Withdrawal) (n : WithdrawalIndex) (k : ℕ)
      {r : WithdrawalsPart},
    -- The partial withdrawals loop succeeds.
    getPendingPartialWithdrawals.loop s prior e limit q ws n k = .ok r →
    (∃ more, r.withdrawals = ws ++ more) ∧
    ∃ J : ℕ → ℕ, J 0 = ws.size ∧ (∀ i, J i ≤ r.withdrawals.size) ∧
    ∀ (i : ℕ) (x : PendingPartialWithdrawal), q[i]? = some x → k + i < r.processedCount →
      x.withdrawableEpoch ≤ e ∧ ∃ (v : Validator) (b : Gwei),
        getValidator s x.validatorIndex = .ok v ∧
        getBalanceAfterWithdrawals s x.validatorIndex
          (prior ++ r.withdrawals.extract 0 (J i)) = .ok b ∧
        if isEligibleForPartialWithdrawals p v b = true then
          J (i + 1) = J i + 1 ∧ ∃ w, r.withdrawals[J i]? = some w ∧
            w.validatorIndex = x.validatorIndex ∧
            w.address = credentialAddress v.withdrawalCredentials ∧
            w.amount = min (b - p.MIN_ACTIVATION_BALANCE) x.amount
        else J (i + 1) = J i
  | [], ws, n, k, r, ok => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨⟨#[], by simp⟩, fun _ => ws.size, rfl, fun _ => le_rfl, by simp⟩
  | x :: q, ws, n, k, r, ok => by
    simp only [getPendingPartialWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact ⟨⟨#[], by simp⟩, fun _ => ws.size, rfl, fun _ => le_rfl,
        fun i y _ h => absurd h (by simp)⟩
    rename_i stop
    have d : x.withdrawableEpoch ≤ e := UInt64.not_lt.mp fun h => stop (.inl h)
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨v, vo, b, bo, ok⟩ := ok
    split at ok
    · rename_i el
      simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨⟨a, n'⟩, ao, ok⟩ := ok
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at ao
      obtain ⟨_, _, rfl, rfl⟩ := ao
      obtain ⟨⟨more, e⟩, J, j0, jr, h⟩ := pays q _ _ _ ok
      have z := congrArg Array.size e
      simp only [Array.size_append, Array.size_push] at z j0
      refine ⟨⟨#[_] ++ more, by rw [e, Array.push_eq_append, Array.append_assoc]⟩,
        fun i => i.casesOn ws.size J, rfl, ?_, ?_⟩
      · rintro (_ | i)
        · change ws.size ≤ _; omega
        · exact jr i
      rintro (_ | i) y hy hi
      · cases hy
        have g := congrArg (·[ws.size]?) e
        simp only [Array.push_eq_append, Array.append_assoc] at g
        rw [Array.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          Array.getElem?_append_left (by simp)] at g
        refine ⟨d, v, b, vo, ?_, ?_⟩
        · change getBalanceAfterWithdrawals s _ (prior ++ r.withdrawals.extract 0 ws.size) = _
          rw [e, Array.push_eq_append, Array.append_assoc, firsts]; exact bo
        · rw [ite_eq_left el]
          exact ⟨j0, _, g, rfl, rfl, rfl⟩
      · exact h i y (by simpa using hy) (by omega)
    · rename_i el
      obtain ⟨⟨more, e⟩, J, j0, jr, h⟩ := pays q _ _ _ ok
      have z := congrArg Array.size e
      simp only [Array.size_append] at z
      refine ⟨⟨more, e⟩, fun i => i.casesOn ws.size J, rfl, ?_, ?_⟩
      · rintro (_ | i)
        · change ws.size ≤ _; omega
        · exact jr i
      rintro (_ | i) y hy hi
      · cases hy
        refine ⟨d, v, b, vo, ?_, ?_⟩
        · change getBalanceAfterWithdrawals s _ (prior ++ r.withdrawals.extract 0 ws.size) = _
          rw [e, firsts]; exact bo
        · rw [ite_eq_right el]; exact j0
      · exact h i y (by simpa using hy) (by omega)
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-! ## The queue between two reads -/

/-- The queue only gains ordered entries at its end after the exit queue. -/
private def Grow (c : Config) (s t : BeaconState p f) : Prop :=
  ∀ el : .pectra ≤ f, ∃ a : List PendingPartialWithdrawal,
    (t.pendingPartialWithdrawals el).data.toList =
      (s.pendingPartialWithdrawals el).data.toList ++ a ∧
    (s.earliestExitEpoch el).toNat ≤ (t.earliestExitEpoch el).toNat ∧
    (∀ w ∈ a, (s.earliestExitEpoch el).toNat + c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        w.withdrawableEpoch.toNat ∧ w.withdrawableEpoch.toNat ≤
      (t.earliestExitEpoch el).toNat + c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
    a.Pairwise (fun v w => v.withdrawableEpoch.toNat ≤ w.withdrawableEpoch.toNat)

private theorem Grow.of_eq (q : ∀ el : .pectra ≤ f, (t.pendingPartialWithdrawals el).data =
      (s.pendingPartialWithdrawals el).data)
    (e : ∀ el : .pectra ≤ f, (s.earliestExitEpoch el).toNat ≤ (t.earliestExitEpoch el).toNat) :
    Grow c s t := fun el => ⟨[], by rw [q el, List.append_nil], e el, by simp, by simp⟩

private theorem Grow.refl (s : BeaconState p f) : Grow c s s :=
  .of_eq (fun _ => rfl) fun _ => le_rfl

private theorem Grow.same (h : ∀ el : .pectra ≤ f, departureQueues el t = departureQueues el s) :
    Grow c s t :=
  .of_eq (fun el => congrArg (·.2.2.2.2) (h el))
    fun el => le_of_eq (congrArg (·.1.toNat) (h el)).symm

private theorem Grow.trans (one : Grow c s t) (two : Grow c t u) : Grow c s u := by
  intro el
  obtain ⟨a, q, e, b, o⟩ := one el
  obtain ⟨a', q', e', b', o'⟩ := two el
  refine ⟨a ++ a', by rw [q', q, List.append_assoc], e.trans e', fun w m => ?_,
    List.pairwise_append.mpr ⟨o, o', fun v hv w hw => (b v hv).2.trans (b' w hw).1⟩⟩
  rcases List.mem_append.mp m with m | m
  · have := b w m; omega
  · have := b' w m; omega

private theorem Grow.fold {α ε : Type} {g : BeaconState p f → α → Except ε (BeaconState p f)}
    (h : ∀ a i b, g a i = .ok b → Grow c a b) {l : List α} (ok : l.foldlM g s = .ok t) :
    Grow c s t :=
  foldlM_ok_rel (Grow c) .refl (fun a b => a.trans b) h ok

/-- The queue is the same, and the end of the exit queue has not moved back. -/
private def Idle (s t : BeaconState p f) : Prop :=
  ∀ el : .pectra ≤ f, (t.pendingPartialWithdrawals el).data =
      (s.pendingPartialWithdrawals el).data ∧
    (s.earliestExitEpoch el).toNat ≤ (t.earliestExitEpoch el).toNat

private theorem Idle.refl (s : BeaconState p f) : Idle s s := fun _ => ⟨rfl, le_rfl⟩

private theorem Idle.trans (a : Idle s t) (b : Idle t u) : Idle s u := fun el =>
  ⟨(b el).1.trans (a el).1, (a el).2.trans (b el).2⟩

private theorem Idle.same (h : ∀ el : .pectra ≤ f, departureQueues el t = departureQueues el s) :
    Idle s t := fun el => ⟨congrArg (·.2.2.2.2) (h el), le_of_eq (congrArg (·.1.toNat) (h el)).symm⟩

private theorem Idle.grow (h : Idle s t) : Grow c s t :=
  .of_eq (fun el => (h el).1) fun el => (h el).2

/-- The start of an exit keeps the queue and never moves the end of the exit queue back. -/
private theorem idle_exit {i : ValidatorIndex} (ok : initiateValidatorExit c s i = .ok t) :
    Idle s t := by
  refine fun el => ⟨congrArg (·.data) (pendingPartialWithdrawals_initiateValidatorExit ok), ?_⟩
  obtain ⟨v, -, ⟨-, rfl⟩ | ⟨-, q, e, w, h, -, st⟩⟩ := initiateValidatorExit_ok ok
  · exact le_rfl
  · simp only [exitEpochAndUpdateChurnAtFork, el, ↓reduceDIte] at h
    have a := (computeExitEpochAndUpdateChurn_first h).2
    have b := (computeExitEpochAndUpdateChurn_earliest h).1
    obtain ⟨_, rfl⟩ := setValidator_ok st
    rw [← b] at a
    exact UInt64.le_iff_toNat_le.mp a

/-- An accepted request adds its entry at the end, at the epoch that the exit queue gives. -/
private theorem grow_partial {el : .pectra ≤ f} {i : ValidatorIndex} {v : Validator} {m o : Gwei}
    (ok : requestPartialWithdrawal c s el i v m o = .ok t) : Grow c s t := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨b, -, k, -, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨q, e⟩, h, w, d, r, ap, rfl⟩ := ok
    have a := UInt64.le_iff_toNat_le.mp (computeExitEpochAndUpdateChurn_first h).2
    have x := (computeExitEpochAndUpdateChurn_earliest h).1
    have z := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp d)).2
    have y : q.pendingPartialWithdrawals el = s.pendingPartialWithdrawals el := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps h
      rfl
    dsimp only at z
    intro el'
    refine ⟨[⟨i, min (b - k) m, w⟩], ?_, ?_, fun n hn => ?_, by simp⟩
    · simp only [appendWithinLimit_data ap, Array.toList_push, y]
    · change _ ≤ (q.earliestExitEpoch el).toNat; rw [x]; exact a
    · obtain rfl := List.mem_singleton.mp hn
      change _ ∧ _ ≤ (q.earliestExitEpoch el).toNat + _
      rw [x]; dsimp only; omega
  · cases ok
    exact .refl s

private theorem grow_request {el : .pectra ≤ f} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest c s el r = .ok t) : Grow c s t := by
  rcases withdrawalRequest_cases ok with h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩
  · subst t; exact .refl s
  · exact (idle_exit h).grow
  · exact grow_partial h

private theorem grow_consolidation {el : .pectra ≤ f} {r : ConsolidationRequest}
    (ok : processConsolidationRequest c s el r = .ok t) : Grow c s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, -, h⟩ | ⟨_, _, _, _, -, h⟩
  · exact .refl _
  · exact .same fun e => switchToCompounding_departureQueues e h
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps h
    obtain ⟨_, w⟩ := setValidator_ok run.writtenOk
    refine .of_eq (fun e => ?_) fun e => le_of_eq ?_ <;> rw [ConsolidationRun.result, w] <;> rfl

private theorem grow_slash {i : ValidatorIndex} {w : Option ValidatorIndex}
    (ok : slashValidator c s i w = .ok t) : Grow c s t := by
  by_cases el : .pectra ≤ f
  · obtain ⟨x, xo, h⟩ := slashValidator_departureQueues el ok
    exact (idle_exit xo).grow.trans (.same fun _ => h)
  · exact fun e => absurd e el

private theorem grow_requests {b : BeaconBlockBody p f} {el : .pectra ≤ f ∧ f < .glamsterdam}
    (ok : processExecutionRequests c s b el = .ok t) : Grow c s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, h1, _, h2, h3⟩ := ok
  exact (Grow.fold (fun _ _ _ h => .same fun e => depositRequest_departureQueues e h) h1).trans
    ((Grow.fold (fun _ _ _ h => grow_request h) h2).trans
      (Grow.fold (fun _ _ _ h => grow_consolidation h) h3))

/-- The operations of a block. -/
private theorem grow_operations {b : BeaconBlockBody p f} {n : Slot}
    (ok : processOperations c K s b n = .ok t) : Grow c s t := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := processOperations_folds_of (Grow c) .refl
    (fun a b => a.trans b) (fun h => .same fun e => deposit_departureQueues e h)
    (fun h => (idle_exit (processVoluntaryExit_initiates h)).grow)
    (fun h => .same fun e => credentials_departureQueues e h) (fun h => grow_requests h) ok
  exact (Grow.fold (fun _ _ _ h =>
      grow_slash (slashValidator_of_processProposerSlashing h)) h1).trans
    ((Grow.fold (fun _ _ _ h => foldlM_slashIfSlashable_rel (Grow c) .refl .trans
      (fun _ _ x => grow_slash x) (foldlM_slashIfSlashable_of_processAttesterSlashing h)) h2).trans
    ((Grow.fold (fun _ _ _ h => .same fun e => attestation_departureQueues e h) h3).trans h4))

/-! ## Slots -/

private theorem idleLaws : EpochFrameLaws (@Idle p f) where
  refl := .refl
  trans := .trans
  setValidatorAt := fun h _ _ _ _ _ => .same fun e => departureQueues_setValidatorAt e h
  increaseBalance := fun h => .same fun e => departureQueues_increase e h
  decreaseBalance := fun h => .same fun e => departureQueues_decrease e h
  initiateValidatorExit := idle_exit
  addValidatorToRegistry := fun h _ => .same fun e => addValidator_departureQueues e h
  eth1DataVotes _ _ := .same fun _ => rfl
  inactivityScores _ _ := .same fun _ => rfl
  slashings _ _ := .same fun _ => rfl
  randaoMixes _ _ := .same fun _ => rfl
  historicalRoots _ _ := .same fun _ => rfl
  historicalSummaries _ _ := .same fun _ => rfl
  participationRecords _ := .same fun _ => rfl
  pendingDeposits _ _ _ := .same fun _ => rfl
  pendingConsolidations _ _ := .same fun _ => rfl
  syncCommittees _ _ _ := .same fun _ => rfl
  proposerLookahead _ _ := .same fun _ => rfl
  ptcWindow _ _ := .same fun _ => rfl

/-- One slot, with the end of an epoch if it is one. -/
private theorem idle_slot (el : .altair ≤ f) (ok : advanceSlot c K s = .ok t) : Idle s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, ce⟩ := processSlot_ok run.cachedOk
  have a : Idle s run.cached := by rw [ce]; exact .same fun _ => rfl
  have z : Idle run.epoched run.result := .same fun _ => rfl
  refine a.trans (.trans ?_ z)
  obtain ⟨_, h⟩ | ⟨_, h⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [processEpoch_of_altair el] at h
    obtain ⟨j, r, jo, h1, h2⟩ := idleLaws.processEpochAltair_rotationSplit
      (fun _ ok => by rw [processBuilderPendingPayments_eq ok]; exact .same fun _ => rfl) h
    exact (Idle.same fun e => justification_departureQueues e jo).trans <| h1.trans <|
      (show Idle r (processParticipationFlagUpdates r el) from .same fun _ => rfl).trans h2
  · rw [h]; exact .refl _
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-! ## One block -/

/-- The withdrawals that a payload can give to the queue before Gloas. -/
private abbrev places (p : Preset) : ℕ :=
  min p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1)

/-- What the first `k` entries of the queue of `s` get from the withdrawals `W` of a payload. -/
private def Paid (s : BeaconState p f) (el : .pectra ≤ f) (W : Array Withdrawal) (k : ℕ) : Prop :=
  ∃ J : ℕ → ℕ, J 0 = 0 ∧ ∀ n < k, ∀ x : PendingPartialWithdrawal,
    (s.pendingPartialWithdrawals el).data.toList[n]? = some x →
    x.withdrawableEpoch ≤ getCurrentEpoch s ∧ ∃ (v : Validator) (b : Gwei),
      getValidator s x.validatorIndex = .ok v ∧
      getBalanceAfterWithdrawals s x.validatorIndex (W.extract 0 (J n)) = .ok b ∧
      if isEligibleForPartialWithdrawals p v b = true then
        J (n + 1) = J n + 1 ∧ ∃ w, W[J n]? = some w ∧ w.validatorIndex = x.validatorIndex ∧
          w.address = credentialAddress v.withdrawalCredentials ∧
          w.amount = min (b - p.MIN_ACTIVATION_BALANCE) x.amount
      else J (n + 1) = J n

/-- The withdrawals of a payload before Gloas: how far they read the queue, and what they pay. -/
private theorem expected {cap : .shapella ≤ f} (el : .pectra ≤ f) (g : f < .glamsterdam)
    {e : ExpectedWithdrawals} (ok : getExpectedWithdrawals s cap = .ok e) :
    (∀ m ≤ (s.pendingPartialWithdrawals el).data.toList.length,
      (∀ w ∈ (s.pendingPartialWithdrawals el).data.toList.take m,
        w.withdrawableEpoch ≤ getCurrentEpoch s) →
      min m (places p) ≤ e.processedPartialWithdrawalsCount.toNat) ∧
    Paid s el e.withdrawals e.processedPartialWithdrawalsCount.toNat := by
  obtain ⟨prior, ps, a, b, h, z⟩ := getExpectedWithdrawals_partials el ok
  obtain ⟨-, rfl, rfl⟩ | ⟨g', -⟩ := z
  swap
  · exact absurd g' (Nat.not_le_of_lt g)
  obtain ⟨bs, qs, cs, ss, n1, n2, n3, n4, k1, k2, k3, k4, W, -, -, B, Q, -, -, C, -⟩ :=
    getExpectedWithdrawals_parts ok
  obtain ⟨rfl, rfl⟩ := B g
  obtain ⟨rfl, -⟩ := C g
  have E := Except.ok.inj (h.symm.trans (Q el))
  obtain rfl : ps = qs := congrArg (·.withdrawals) E
  unfold getPendingPartialWithdrawals at h
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at h
  obtain ⟨room, ro, _, _, h⟩ := h
  refine ⟨fun m le due => ?_, ?_⟩
  · have r := reads _ _ _ _ m due le h
    have e := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp ro)).2
    have z : (#[] : Array Withdrawal).size = 0 := rfl
    simp only [z, places] at r e ⊢
    simp at r e
    omega
  · obtain ⟨-, J, j0, jr, h⟩ := pays _ _ _ _ h
    refine ⟨J, j0, fun i hi x hx => ?_⟩
    obtain ⟨d, v, b, hv, hb, y⟩ := h i x hx (by simpa using hi)
    have le := jr i
    dsimp only at le hb y
    refine ⟨d, v, b, hv, ?_, ?_⟩
    · rw [W]
      simp only [Array.empty_append, Array.append_empty] at hb ⊢
      rw [Array.extract_append, Nat.zero_sub, Nat.sub_eq_zero_of_le le]
      simpa using hb
    · split at y
      · rename_i el
        obtain ⟨j1, w, hw, r⟩ := y
        rw [ite_eq_left el]
        refine ⟨j1, w, ?_, r⟩
        rw [W]
        simp only [Array.empty_append, Array.append_empty]
        rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hw).1, hw]
      · rename_i el
        rw [ite_eq_right el]; exact y

/-- One signed block before Gloas reads a prefix of the queue and only appends at the end. -/
private theorem block {E : ExecutionEngine p f} {B : SignedBeaconBlock p f}
    -- The fork is between Electra and before Gloas.
    (el : .pectra ≤ f) (g : f < .glamsterdam)
    -- The signed block is accepted.
    (ok : applySignedBlock c K E s B true = .ok t) :
    -- Some intermediate state `u` drops `k` entries and then only grows into `t`.
    ∃ (k : ℕ) (u : BeaconState p f),
      (u.pendingPartialWithdrawals el).data.toList =
        (s.pendingPartialWithdrawals el).data.toList.drop k ∧
      -- The exit queue epoch is kept and the rest of the block only appends ordered entries.
      u.earliestExitEpoch el = s.earliestExitEpoch el ∧ Grow c u t ∧
      -- At least `min m (places p)` due prefix entries are processed.
      (∀ m ≤ (s.pendingPartialWithdrawals el).data.toList.length,
        (∀ w ∈ (s.pendingPartialWithdrawals el).data.toList.take m,
          w.withdrawableEpoch ≤ getCurrentEpoch s) → min m (places p) ≤ k) ∧
      -- The payload pays each eligible processed entry.
      Paid s el ((B.message.body.executionPayload ⟨Nat.le_trans (by decide) el, g⟩).withdrawals
        (Nat.le_trans (by decide) el)).data k := by
  obtain ⟨sr, rfl⟩ := applySignedBlock_steps ok
  have bel : .bellatrix ≤ f := Nat.le_trans (by decide) el
  have cap : .shapella ≤ f := Nat.le_trans (by decide) el
  obtain ⟨run, z⟩ := processBlock_ok sr.processedOk
  have ho := run.input.headedOk
  rw [run.input.parentedBefore g] at ho
  obtain ⟨xr, xe⟩ := processBlockExecution_ok (run.input.executedOk bel)
  obtain ⟨e, eo, W, -⟩ := processWithdrawals_expected g (xr.withdrawnOk cap)
  obtain ⟨-, e', eo', q⟩ | ⟨g', -⟩ := blockExecution_departureQueues el (run.input.executedOk bel)
  swap
  · exact absurd g' (Nat.not_le_of_lt g)
  obtain rfl := Except.ok.inj (eo.symm.trans eo')
  obtain ⟨h1, h2⟩ := expected el g eo
  obtain ⟨-, -, ve⟩ := processEth1Data_eq run.input.votedOk
  obtain ⟨_, re⟩ := processRandao_eq run.input.revealedOk
  have G := grow_operations run.operatedOk
  obtain ⟨_, se⟩ := processSyncAggregate_eq (run.syncedOk (Nat.le_trans (by decide) el))
  obtain ⟨_, _, he⟩ := processBlockHeader_eq ho
  generalize run.input.headed = h at *
  subst he
  refine ⟨e.processedPartialWithdrawalsCount.toNat,
    updatePendingPartialWithdrawals s el e.processedPartialWithdrawalsCount,
    updatePendingPartialWithdrawals_toList _ _ _, rfl, ?_, h1, ?_⟩
  · refine (Grow.same fun _ => ?_).trans (G.trans (.same fun _ => ?_))
    · have a : departureQueues el run.input.result = departureQueues el run.input.executed := by
        change departureQueues el run.input.voted = _
        have v' := congrArg (departureQueues el) ve
        rw [re] at v'
        exact v'
      exact a.trans (q.trans rfl)
    · change departureQueues el sr.processed = _
      rw [z]; change departureQueues el run.synced = _
      rw [se]; rfl
  · rw [show ((B.message.body.executionPayload ⟨Nat.le_trans (by decide) el, g⟩).withdrawals
      (Nat.le_trans (by decide) el)).data = e.withdrawals from W]
    exact h2
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-! ## The order of the queue along a run -/

/-- Queue entries are ordered by withdrawable epoch and bounded by exit epoch plus delay. -/
private def Ord (c : Config) (s : BeaconState p f) : Prop :=
  ∀ el : .pectra ≤ f,
    (s.pendingPartialWithdrawals el).data.toList.Pairwise
      (fun v w => v.withdrawableEpoch.toNat ≤ w.withdrawableEpoch.toNat) ∧
    ∀ w ∈ (s.pendingPartialWithdrawals el).data.toList, w.withdrawableEpoch.toNat ≤
      (s.earliestExitEpoch el).toNat + c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

private theorem Ord.grow (o : Ord c s) (g : Grow c s t) : Ord c t := by
  intro el
  obtain ⟨o1, o2⟩ := o el
  obtain ⟨a, q, e, b, r⟩ := g el
  rw [q]
  refine ⟨List.pairwise_append.mpr ⟨o1, r, fun v hv w hw => (o2 v hv).trans (b w hw).1⟩, ?_⟩
  intro w m
  rcases List.mem_append.mp m with m | m
  · have := o2 w m; omega
  · exact (b w m).2

/-- The upgrade to Electra starts with an empty queue. -/
private theorem electra_empty {x : BeaconState p .dencun} {y : BeaconState p .pectra}
    (ok : upgradeToElectra c x = .ok y) (el : Fork.pectra ≤ .pectra) :
    (y.pendingPartialWithdrawals el).data.toList = [] := by
  simp only [upgradeToElectra, bind_ok_iff] at ok
  obtain ⟨_, _, _, _, _, _, _, _, m, h1, h2⟩ := ok
  let R := fun a b : BeaconState p .pectra =>
    b.pendingPartialWithdrawals = a.pendingPartialWithdrawals
  have k1 := foldlM_ok_rel R (fun _ => rfl) (fun a b => b.trans a) (fun _ _ _ ok => by
    simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, b, balance, _, set, rfl⟩ := ok
    obtain ⟨_, rfl⟩ := setBalance_ok balance
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl) h1
  have k2 := foldlM_ok_rel R (fun _ => rfl) (fun a b => b.trans a) (fun _ _ _ ok => by
    rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, h⟩
    · rfl
    · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes h
      rfl) h2
  rw [show y.pendingPartialWithdrawals = _ from k2.trans k1]
  simp [carryFields, show ¬ Fork.pectra ≤ .dencun from by decide]

/-- One upgrade before Gloas keeps the queue from Electra or enters Electra with an empty queue. -/
private theorem upgrade {x : ForkedBeaconState p} {y : {y : ForkedBeaconState p // x.fork < y.fork}}
    (ok : upgradeNext c K x = .ok y) (g : y.val.fork < .glamsterdam) (el : .pectra ≤ y.val.fork) :
    (∃ el' : .pectra ≤ x.fork, (y.val.state.pendingPartialWithdrawals el).data =
        (x.state.pendingPartialWithdrawals el').data ∧
      y.val.state.earliestExitEpoch el = x.state.earliestExitEpoch el') ∨
    (x.fork < .pectra ∧ (y.val.state.pendingPartialWithdrawals el).data.toList = []) := by
  obtain ⟨f, x⟩ := x
  cases f <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, _, rfl⟩ := ok; exact absurd el (show ¬ Fork.pectra ≤ .altair by decide)
  · subst ok; exact absurd el (show ¬ Fork.pectra ≤ .bellatrix by decide)
  · subst ok; exact absurd el (show ¬ Fork.pectra ≤ .shapella by decide)
  · subst ok; exact absurd el (show ¬ Fork.pectra ≤ .dencun by decide)
  · obtain ⟨z, h, rfl⟩ := ok
    exact .inr ⟨show Fork.dencun < .pectra by decide, electra_empty h el⟩
  · obtain ⟨z, h, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact .inl ⟨show Fork.pectra ≤ .pectra by decide, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := ok; exact absurd g (show ¬ Fork.glamsterdam < .glamsterdam by decide)

private theorem ord_upgrades {x y : ForkedBeaconState p} (ok : processUpgrades c K x = .ok y)
    (g : y.fork < .glamsterdam) (o : Ord c x.state) : Ord c y.state := by
  refine processUpgrades_induction (property := fun z => z.fork < .glamsterdam → Ord c z.state)
    (fun {x y} o ok g => ?_) (fun _ => o) ok g
  intro el
  obtain ⟨el', q, e⟩ | ⟨-, q⟩ := upgrade ok g el
  · rw [q, e]; exact o (Nat.lt_trans y.property g) el'
  · rw [q]; exact ⟨.nil, by simp⟩

/-- From Electra to before Gloas the upgrades keep the queue and the end of the exit queue. -/
private theorem keep_upgrades {x y : ForkedBeaconState p} (ok : processUpgrades c K x = .ok y)
    (el : .pectra ≤ x.fork) (g : y.fork < .glamsterdam) (el' : .pectra ≤ y.fork) :
    (y.state.pendingPartialWithdrawals el').data = (x.state.pendingPartialWithdrawals el).data ∧
      y.state.earliestExitEpoch el' = x.state.earliestExitEpoch el := by
  refine (processUpgrades_induction (property := fun z => .pectra ≤ z.fork ∧
    ∀ el' : .pectra ≤ z.fork, z.fork < .glamsterdam →
    (z.state.pendingPartialWithdrawals el').data = (x.state.pendingPartialWithdrawals el).data ∧
      z.state.earliestExitEpoch el' = x.state.earliestExitEpoch el)
    (fun {a b} h ok => ⟨Nat.le_trans h.1 (Nat.le_of_lt b.property), fun e g => ?_⟩)
    ⟨el, fun _ _ => ⟨rfl, rfl⟩⟩ ok).2 el' g
  obtain ⟨e', q, r⟩ | ⟨l, -⟩ := upgrade ok g e
  · have := h.2 e' (Nat.lt_trans b.property g)
    exact ⟨q.trans this.1, r.trans this.2⟩
  · exact absurd h.1 (Nat.not_le_of_lt l)

/-- A slot step before Gloas. -/
private theorem slot_step {x y : ForkedBeaconState p} (ok : advanceSlotAcross c K x = .ok y)
    (g : y.fork < .glamsterdam) :
    (Ord c x.state → Ord c y.state) ∧
    ∀ (el : .pectra ≤ x.fork) (el' : .pectra ≤ y.fork),
      (y.state.pendingPartialWithdrawals el').data = (x.state.pendingPartialWithdrawals el).data ∧
      (x.state.earliestExitEpoch el).toNat ≤ (y.state.earliestExitEpoch el').toNat := by
  obtain ⟨m, h, w⟩ := bind_ok_iff.mp ok
  refine ⟨fun o => ord_upgrades w g ?_, fun el el' => ?_⟩
  · by_cases al : .altair ≤ x.fork
    · exact o.grow (idle_slot al h).grow
    · exact fun el => absurd (Nat.le_trans (by decide) el) al
  · obtain ⟨a, b⟩ := keep_upgrades w el g el'
    obtain ⟨a', b'⟩ := idle_slot (Nat.le_trans (by decide) el) h el
    exact ⟨a.trans a', by rw [b]; exact b'⟩

/-- Along every run from a genesis state to a state before Gloas the queue is in order. -/
private theorem ord_run {g x : ForkedBeaconState p} (gen : Genesis c K g) (run : Run c K g x)
    (early : x.fork < .glamsterdam) : Ord c x.state := by
  induction run with
  | nil => exact fun el => absurd el (by rw [gen.phase0]; decide)
  | @snoc x y pre st ih =>
    have o := ih (Nat.lt_of_le_of_lt st.chainStep.fork_le early)
    cases st with
    | slot ok => exact (slot_step ok early).1 o
    | @block f a b E B due ok =>
      by_cases el : .pectra ≤ f
      · obtain ⟨k, u, q, e, g, -, -⟩ := block el early ok
        refine Ord.grow (fun el' => ?_) g
        obtain ⟨o1, o2⟩ := o el
        rw [q, e]
        exact ⟨o1.sublist (List.drop_sublist _ _), fun w m => o2 w (List.mem_of_mem_drop m)⟩
      · exact fun e => absurd e el
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks}

/-! ## An entry along a run -/

/-- Some block of the run reads, pays for, and removes entry `i` of `Q`. -/
private def Served {x y : ForkedBeaconState p} (run : Run c K x y)
    (Q : List PendingPartialWithdrawal) (i : ℕ) : Prop :=
  ∃ (f : Fork) (h : .pectra ≤ f ∧ f < .glamsterdam) (s t : BeaconState p f)
    (E : ExecutionEngine p f) (B : SignedBeaconBlock p f) (due : upgradeDue c ⟨f, s⟩ = false)
    (ok : applySignedBlock c K E s B true = .ok t) (l k : ℕ) (a a' : List PendingPartialWithdrawal),
    run.Contains (.block E B due ok) ∧ l ≤ i ∧ l < k ∧
    (s.pendingPartialWithdrawals h.1).data.toList = Q.drop (i - l) ++ a ∧
    (t.pendingPartialWithdrawals h.1).data.toList =
      (s.pendingPartialWithdrawals h.1).data.toList.drop k ++ a' ∧
    Paid s h.1 ((B.message.body.executionPayload ⟨Nat.le_trans (by decide) h.1, h.2⟩).withdrawals
      (Nat.le_trans (by decide) h.1)).data k

private theorem place {Q a : List PendingPartialWithdrawal} {i l : ℕ}
    {w : PendingPartialWithdrawal}
    (h : Q[i]? = some w) (le : l ≤ i) : (Q.drop (i - l) ++ a)[l]? = some w := by
  have := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop,
    show i - l + l = i by omega, h]

private theorem moves {Q a b : List PendingPartialWithdrawal} {i l k : ℕ} (hi : i < Q.length)
    (le : l ≤ i) (hk : k ≤ l) :
    (Q.drop (i - l) ++ a).drop k ++ b = Q.drop (i - (l - k)) ++ (a ++ b) := by
  rw [List.drop_append_of_le_length (by simp; omega), List.drop_drop, List.append_assoc,
    show i - l + k = i - (l - k) by omega]

/-- Along a run, a queued entry is served or advances by the sweep cap per block once due. -/
private theorem walk {x y : ForkedBeaconState p}
    -- The run from `x` to `y` stays between Electra and before Gloas.
    (run : Run c K x y) (el : .pectra ≤ x.fork) (el' : .pectra ≤ y.fork) (g : y.fork < .glamsterdam)
    -- The queue at `x` satisfies the ordering invariant.
    (o : Ord c x.state)
    {i : ℕ} {w : PendingPartialWithdrawal}
    -- Entry `w` sits at index `i` at state `x`.
    (h : (x.state.pendingPartialWithdrawals el).data.toList[i]? = some w) :
    -- Either a block in the run serves entry `i`,
    Served run (x.state.pendingPartialWithdrawals el).data.toList i ∨
    -- or the ordering invariant holds and entry `i` remains at index `l ≤ i`,
    Ord c y.state ∧ ∃ l ≤ i, ∃ a, (y.state.pendingPartialWithdrawals el').data.toList =
        (x.state.pendingPartialWithdrawals el).data.toList.drop (i - l) ++ a ∧
      -- advancing by at least `places p` per block once due.
      (w.withdrawableEpoch ≤ getCurrentEpoch x.state → l + places p * run.blockCount ≤ i) := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  induction run with
  | nil => exact .inr ⟨o, i, le_rfl, [], by simp, fun _ => by simp [Run.blockCount]⟩
  | @snoc z y pre st ih =>
    have em : .pectra ≤ z.fork := Nat.le_trans el (fork_le_of_chainSteps pre.chainSteps)
    rcases ih em (Nat.lt_of_le_of_lt st.chainStep.fork_le g) with
      ⟨f, hf, s, t, E, B, due, ok, l, k, a, a', m, r⟩ | ⟨oz, l, le, a, q, n⟩
    · exact .inl ⟨f, hf, s, t, E, B, due, ok, l, k, a, a', .earlier m st, r⟩
    have now := currentEpoch_le_of_chainSteps pre.chainSteps
    cases st with
    | slot ok =>
      obtain ⟨o', s⟩ := slot_step ok g
      exact .inr ⟨o' oz, l, le, a, by rw [(s em el').1, q], by simpa [Run.blockCount] using n⟩
    | @block f s t E B due ok =>
      obtain ⟨k, u, qu, eu, gr, rd, py⟩ := block em g ok
      obtain ⟨b, qt, -, -, -⟩ := gr em
      have hl : (s.pendingPartialWithdrawals em).data.toList[l]? = some w := by
        rw [show (s.pendingPartialWithdrawals em).data.toList = _ from q]; exact place h le
      by_cases lk : l < k
      · exact .inl ⟨f, ⟨em, g⟩, s, t, E, B, due, ok, l, k, a, b, .last pre _, le, lk, q,
          by rw [qt, qu], py⟩
      · refine .inr ⟨?_, l - k, by omega, a ++ b, ?_, fun d => ?_⟩
        · refine Ord.grow (fun e => ?_) gr
          obtain ⟨o1, o2⟩ := oz em
          rw [qu, eu]
          exact ⟨o1.sublist (List.drop_sublist _ _), fun w m => o2 w (List.mem_of_mem_drop m)⟩
        · change (t.pendingPartialWithdrawals em).data.toList = _
          rw [qt, qu, show (s.pendingPartialWithdrawals em).data.toList = _ from q]
          exact moves hi le (by omega)
        · have n' := n d
          have ll := (List.getElem?_eq_some_iff.mp hl).1
          have r := rd (l + 1) ll fun v hv => by
            obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.mp hv
            have hw := (List.getElem?_eq_some_iff.mp hl).2
            refine UInt64.le_iff_toNat_le.mpr (Nat.le_trans ?_
              (UInt64.le_iff_toNat_le.mp (UInt64.le_trans d now)))
            rw [← hw, ← e]
            rcases Nat.lt_or_eq_of_le (show j ≤ l by omega) with x | x
            · exact List.pairwise_iff_getElem.mp (oz em).1 j l _ _ x
            · subst x; exact le_rfl
          simp only [Run.blockCount, Nat.mul_succ]
          omega

private theorem Contains.left {x m y a b : ForkedBeaconState p} {one : Run c K x m}
    (two : Run c K m y)
    {st : Step c K a b} (h : one.Contains st) : (one.append two).Contains st := by
  induction two with
  | nil => exact h
  | snoc _ s ih => exact .earlier ih s

private theorem Contains.right {x m y a b : ForkedBeaconState p} (one : Run c K x m)
    {two : Run c K m y}
    {st : Step c K a b} (h : two.Contains st) : (one.append two).Contains st := by
  induction h with
  | last pre s => exact .last _ s
  | earlier _ s ih => exact .earlier ih s

/-! ## The result -/

/-- From Electra to before Gloas, a queued partial withdrawal is paid or dropped by a deadline.

With `i` entries ahead of it, it is processed within `n` blocks once due when `i < cap * n`. -/
theorem pendingPartialWithdrawal_paid_by_deadline
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {g x m y : ForkedBeaconState preset}
    -- The run starts from a genesis state.
    (genesis : Genesis config checks g)
    -- The run reaches state `x` from genesis.
    (before : Run config checks g x)
    -- The run advances from `x` to `m`, where the entry is due.
    (wait : Run config checks x m)
    -- The run advances from `m` to `y` with enough blocks to drain the prefix.
    (run : Run config checks m y)
    -- State `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- State `y` is before Gloas.
    (fulu : y.fork < .glamsterdam)
    {i : ℕ} {w : PendingPartialWithdrawal}
    -- Entry `w` sits at position `i` in the partial withdrawal queue at `x`.
    (queued : (x.state.pendingPartialWithdrawals electra).data.toList[i]? = some w)
    -- Entry `w` is due at state `m`.
    (due : w.withdrawableEpoch ≤ getCurrentEpoch m.state)
    -- The block count from `m` to `y` exceeds the per-block sweep budget needed for `i` entries.
    (blocks : i <
      min preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat
        (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.blockCount) :
    -- Entry `w` has withdrawable epoch bounded by the exit queue plus withdrawal delay.
    w.withdrawableEpoch.toNat ≤ (x.state.earliestExitEpoch electra).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
    -- Some accepted block in `wait.append run` processes `w` before Gloas.
    ∃ (f : Fork) (h : .pectra ≤ f ∧ f < .glamsterdam) (s t : BeaconState preset f)
      (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (current : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t)
      (l k : ℕ) (a a' : List PendingPartialWithdrawal),
      -- The block step appears in the combined run.
      (wait.append run).Contains (.block engine signed current ok) ∧
      -- Entry `w` has moved up to index `l ≤ i` and lies within the `k` entries processed.
      l ≤ i ∧ l < k ∧ (s.pendingPartialWithdrawals h.1).data.toList[l]? = some w ∧
      -- The pre-block queue is the tail from `i - l` followed by later arrivals.
      (s.pendingPartialWithdrawals h.1).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList.drop (i - l) ++ a ∧
      -- The post-block queue drops the `k` processed entries and appends any new ones.
      (t.pendingPartialWithdrawals h.1).data.toList =
        (s.pendingPartialWithdrawals h.1).data.toList.drop k ++ a' ∧
      -- The payload's withdrawals pay each eligible processed entry in order.
      let paid := ((signed.message.body.executionPayload
        ⟨Nat.le_trans (by decide) h.1, h.2⟩).withdrawals (Nat.le_trans (by decide) h.1)).data
      ∃ place : ℕ → ℕ, place 0 = 0 ∧ ∀ n < k, ∀ e : PendingPartialWithdrawal,
        (s.pendingPartialWithdrawals h.1).data.toList[n]? = some e →
        e.withdrawableEpoch ≤ getCurrentEpoch s ∧ ∃ (v : Validator) (left : Gwei),
          getValidator s e.validatorIndex = .ok v ∧
          -- The validator's balance after earlier withdrawals in the payload is `left`.
          getBalanceAfterWithdrawals s e.validatorIndex (paid.extract 0 (place n)) = .ok left ∧
          if isEligibleForPartialWithdrawals preset v left = true then
            place (n + 1) = place n + 1 ∧ ∃ q, paid[place n]? = some q ∧
              -- The emitted withdrawal targets the entry's validator index.
              q.validatorIndex = e.validatorIndex ∧
              -- The emitted withdrawal pays the validator's credential address.
              q.address = credentialAddress v.withdrawalCredentials ∧
              -- The emitted withdrawal amount is the excess balance capped by the request.
              q.amount = min (left - preset.MIN_ACTIVATION_BALANCE) e.amount
          else place (n + 1) = place n := by
  have em : .pectra ≤ m.fork := Nat.le_trans electra (fork_le_of_chainSteps wait.chainSteps)
  have ey : .pectra ≤ y.fork := Nat.le_trans em (fork_le_of_chainSteps run.chainSteps)
  have gm : m.fork < .glamsterdam :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) fulu
  have o := ord_run genesis before
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps wait.chainSteps) gm)
  refine ⟨(o electra).2 w (List.mem_of_getElem? queued), ?_⟩
  rcases walk wait electra em gm o queued with
    ⟨f, h, s, t, E, B, d, ok, l, k, a, a', c, l1, lk, qs, r⟩ | ⟨om, l1, le, a1, q1, -⟩
  · exact ⟨f, h, s, t, E, B, d, ok, l, k, a, a', Contains.left run c, l1, lk,
      by rw [qs]; exact place queued l1, qs, r⟩
  rcases walk run em ey fulu om (w := w) (i := l1) (by rw [q1]; exact place queued le) with
    ⟨f, h, s, t, E, B, d, ok, l, k, a, a', c, l2, lk, qs, r⟩ | ⟨-, l, -, a, -, n⟩
  · have z : (s.pendingPartialWithdrawals h.1).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList.drop (i - l) ++ (a1 ++ a) := by
      rw [qs, q1, moves (List.getElem?_eq_some_iff.mp queued).1 le (by omega),
        show l1 - (l1 - l) = l by omega]
    exact ⟨f, h, s, t, E, B, d, ok, l, k, a1 ++ a, a', Contains.right wait c, l2.trans le, lk,
      by rw [z]; exact place queued (l2.trans le), z, r⟩
  · have := n due
    have := blocks.trans_le (Nat.le_add_left _ l)
    exact absurd (blocks.trans_le ((Nat.le_add_left _ l).trans ‹l + _ ≤ l1›)) (by omega)
end


end EthLib.Consensus
