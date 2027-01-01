module

public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Consensus.Proofs.Transition.BuilderBacklog
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Upgrade
import Mathlib.Data.List.Forall2
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts

/-!
# Proofs: a deadline for queued pending partial withdrawals

From Electra on, a due queued partial withdrawal is read in time ([EIP-7251]).

Before Gloas, each payload reads that queue first and pays at most `c` of its entries, set below.

From Gloas, queued builder withdrawals come first, and an empty parent withdraws none ([EIP-7732]).

So the Gloas bound counts the places that blocks on full parents leave after the builders.

The opening builder queue, epoch boundaries and full parents give a lower bound on that count.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md?plain=1#L425-L426
-/

@[expose] public section

namespace EthLib.Consensus


section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {f : Fork} {s : BeaconState p f}

/-- The reading of the queue goes past `m` due entries unless the places run out. -/
private theorem loop_processed_ge {prior : Array Withdrawal} {e : Epoch} {limit : ℕ} :
    -- Take any rest of the queue, withdrawals so far, index, count read and number `m`.
    ∀ (q : List PendingPartialWithdrawal) (ws : Array Withdrawal) (n : WithdrawalIndex) (k m : ℕ)
      {r : WithdrawalsPart},
    -- The first `m` entries of the rest are due.
    (∀ x ∈ q.take m, x.withdrawableEpoch ≤ e) → m ≤ q.length →
    -- The loop gives `r`.
    getPendingPartialWithdrawals.loop s prior e limit q ws n k = .ok r →
    -- It reads `m` more entries, or as many as there are places left.
    k + min m (limit - (prior.size + ws.size)) ≤ r.processedCount
  | [], ws, n, k, m, r, due, le, ok => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp only [List.length_nil] at le
    simp [Nat.le_zero.mp le]
  | x :: q, ws, n, k, 0, r, due, le, ok => by
    obtain ⟨j, e, -⟩ := getPendingPartialWithdrawals_loop_taken _ _ _ _ ok
    simp only [Nat.zero_min, Nat.add_zero]; omega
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
        have h := loop_processed_ge q _ _ _ m dq lq ok
        simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at ao
        obtain ⟨_, _, rfl, rfl⟩ := ao
        simp only [Array.size_push] at h
        omega
      · have h := loop_processed_ge q _ _ _ m dq lq ok
        omega

/-- Characterizes each entry read by the partial withdrawals loop. -/
private theorem loop_pays_entries {prior : Array Withdrawal} {e : Epoch} {limit : ℕ} :
    -- Take any rest of the queue, withdrawals so far, index and count read.
    ∀ (q : List PendingPartialWithdrawal) (ws : Array Withdrawal) (n : WithdrawalIndex) (k : ℕ)
      {r : WithdrawalsPart},
    -- The partial withdrawals loop succeeds.
    getPendingPartialWithdrawals.loop s prior e limit q ws n k = .ok r →
    -- The withdrawals so far are a prefix of the result.
    (∃ more, r.withdrawals = ws ++ more) ∧
    -- `J i` counts the withdrawals before the one for entry `i`.
    ∃ J : ℕ → ℕ, J 0 = ws.size ∧ (∀ i, J i ≤ r.withdrawals.size) ∧
    -- Each entry read is due, and paid at position `J i` if eligible, or dropped.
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
      obtain ⟨⟨more, e⟩, J, j0, jr, h⟩ := loop_pays_entries q _ _ _ ok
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
          rw [e, Array.push_eq_append, Array.append_assoc, Array.extract_append_left,
            Array.extract_size]
          exact bo
        · rw [ite_eq_left el]
          exact ⟨j0, _, g, rfl, rfl, rfl⟩
      · exact h i y (by simpa using hy) (by omega)
    · rename_i el
      obtain ⟨⟨more, e⟩, J, j0, jr, h⟩ := loop_pays_entries q _ _ _ ok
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
          rw [e, Array.extract_append_left, Array.extract_size]; exact bo
        · rw [ite_eq_right el]; exact j0
      · exact h i y (by simpa using hy) (by omega)
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-! ## The queue between two reads -/

/-- The queue only gains ordered entries at its end after the exit queue. -/
private def Appends (c : Config) (s t : BeaconState p f) : Prop :=
  ∀ el : .pectra ≤ f, ∃ a : List PendingPartialWithdrawal,
    (t.pendingPartialWithdrawals el).data.toList =
      (s.pendingPartialWithdrawals el).data.toList ++ a ∧
    (s.earliestExitEpoch el).toNat ≤ (t.earliestExitEpoch el).toNat ∧
    (∀ w ∈ a, (s.earliestExitEpoch el).toNat + c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        w.withdrawableEpoch.toNat ∧ w.withdrawableEpoch.toNat ≤
      (t.earliestExitEpoch el).toNat + c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
    a.Pairwise (fun v w => v.withdrawableEpoch.toNat ≤ w.withdrawableEpoch.toNat)

private theorem Appends.of_eq (q : ∀ el : .pectra ≤ f, (t.pendingPartialWithdrawals el).data =
      (s.pendingPartialWithdrawals el).data)
    (e : ∀ el : .pectra ≤ f, (s.earliestExitEpoch el).toNat ≤ (t.earliestExitEpoch el).toNat) :
    Appends c s t := fun el => ⟨[], by rw [q el, List.append_nil], e el, by simp, by simp⟩

private theorem Appends.refl (s : BeaconState p f) : Appends c s s :=
  .of_eq (fun _ => rfl) fun _ => le_rfl

private theorem Appends.same (h : ∀ el : .pectra ≤ f, departureQueues el t = departureQueues el s) :
    Appends c s t :=
  .of_eq (fun el => congrArg (·.2.2.2.2) (h el))
    fun el => le_of_eq (congrArg (·.1.toNat) (h el)).symm

private theorem Appends.trans (one : Appends c s t) (two : Appends c t u) : Appends c s u := by
  intro el
  obtain ⟨a, q, e, b, o⟩ := one el
  obtain ⟨a', q', e', b', o'⟩ := two el
  refine ⟨a ++ a', by rw [q', q, List.append_assoc], e.trans e', fun w m => ?_,
    List.pairwise_append.mpr ⟨o, o', fun v hv w hw => (b v hv).2.trans (b' w hw).1⟩⟩
  rcases List.mem_append.mp m with m | m
  · have := b w m; omega
  · have := b' w m; omega

private theorem Appends.fold {α ε : Type} {g : BeaconState p f → α → Except ε (BeaconState p f)}
    (h : ∀ a i b, g a i = .ok b → Appends c a b) {l : List α} (ok : l.foldlM g s = .ok t) :
    Appends c s t :=
  foldlM_ok_rel (Appends c) .refl (fun a b => a.trans b) h ok

/-- The queue is the same, and the end of the exit queue has not moved back. -/
private def Keeps (s t : BeaconState p f) : Prop :=
  ∀ el : .pectra ≤ f, (t.pendingPartialWithdrawals el).data =
      (s.pendingPartialWithdrawals el).data ∧
    (s.earliestExitEpoch el).toNat ≤ (t.earliestExitEpoch el).toNat

private theorem Keeps.refl (s : BeaconState p f) : Keeps s s := fun _ => ⟨rfl, le_rfl⟩

private theorem Keeps.trans (a : Keeps s t) (b : Keeps t u) : Keeps s u := fun el =>
  ⟨(b el).1.trans (a el).1, (a el).2.trans (b el).2⟩

private theorem Keeps.same (h : ∀ el : .pectra ≤ f, departureQueues el t = departureQueues el s) :
    Keeps s t := fun el =>
      ⟨congrArg (·.2.2.2.2) (h el), le_of_eq (congrArg (·.1.toNat) (h el)).symm⟩

private theorem Keeps.grow (h : Keeps s t) : Appends c s t :=
  .of_eq (fun el => (h el).1) fun el => (h el).2

/-- The start of an exit keeps the queue and never moves the end of the exit queue back. -/
private theorem keeps_initiateValidatorExit {i : ValidatorIndex}
    (ok : initiateValidatorExit c s i = .ok t) :
    Keeps s t := by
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
private theorem appends_requestPartialWithdrawal {el : .pectra ≤ f} {i : ValidatorIndex}
    {v : Validator} {m o : Gwei}
    (ok : requestPartialWithdrawal c s el i v m o = .ok t) : Appends c s t := by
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

private theorem appends_withdrawalRequest {el : .pectra ≤ f} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest c s el r = .ok t) : Appends c s t := by
  rcases withdrawalRequest_cases ok with h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩
  · subst t; exact .refl s
  · exact (keeps_initiateValidatorExit h).grow
  · exact appends_requestPartialWithdrawal h

private theorem appends_consolidationRequest {el : .pectra ≤ f} {r : ConsolidationRequest}
    (ok : processConsolidationRequest c s el r = .ok t) : Appends c s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, -, h⟩ | ⟨_, _, _, _, -, h⟩
  · exact .refl _
  · exact .same fun e => switchToCompounding_departureQueues e h
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps h
    obtain ⟨_, w⟩ := setValidator_ok run.writtenOk
    refine .of_eq (fun e => ?_) fun e => le_of_eq ?_ <;> rw [ConsolidationRun.result, w] <;> rfl

private theorem keeps_slashValidator {i : ValidatorIndex} {w : Option ValidatorIndex}
    (ok : slashValidator c s i w = .ok t) : Keeps s t := by
  by_cases el : .pectra ≤ f
  · obtain ⟨x, xo, h⟩ := slashValidator_departureQueues el ok
    exact (keeps_initiateValidatorExit xo).trans (.same fun _ => h)
  · exact fun e => absurd e el

private theorem appends_executionRequests {b : BeaconBlockBody p f}
    {el : .pectra ≤ f ∧ f < .glamsterdam}
    (ok : processExecutionRequests c s b el = .ok t) : Appends c s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, h1, _, h2, h3⟩ := ok
  exact (Appends.fold (fun _ _ _ h => .same fun e => depositRequest_departureQueues e h) h1).trans
    ((Appends.fold (fun _ _ _ h => appends_withdrawalRequest h) h2).trans
      (Appends.fold (fun _ _ _ h => appends_consolidationRequest h) h3))

/-- The parent settles its payment and processes requests before the partials are read. -/
private theorem appends_parent {g : .glamsterdam ≤ f} {b : BeaconBlockBody p f}
    (ok : processParentExecutionPayload c K s g b = .ok t) : Appends c s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, a, _, _, _, _, _, _, _, _, paid, deposits, withdrawals, cons, builders, exits, -, -, rfl⟩
  · exact .refl _
  have start : Appends c s a := by rw [settleParentPayment_eq paid]; exact .same fun _ => rfl
  exact start.trans <|
    (Appends.fold (fun _ _ _ h => .same fun e => depositRequest_departureQueues e h)
      deposits).trans <|
    (Appends.fold (fun _ _ _ h => appends_withdrawalRequest h) withdrawals).trans <|
    (Appends.fold (fun _ _ _ h => appends_consolidationRequest h) cons).trans <|
    (Appends.fold (fun _ _ _ h => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders h
      exact .same fun _ => rfl) builders).trans <|
    (Appends.fold (fun _ _ _ h => by
      obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders h
      exact .same fun _ => rfl) exits).trans (.same fun _ => rfl)

/-- Only execution requests can append entries during operations, and only before Gloas. -/
private theorem operations_queue {b : BeaconBlockBody p f} {n : Slot}
    (ok : processOperations c K s b n = .ok t) :
    Appends c s t ∧ (.glamsterdam ≤ f → Keeps s t) := by
  let R := fun a b : BeaconState p f => Appends c a b ∧ (.glamsterdam ≤ f → Keeps a b)
  have of_keeps {a b : BeaconState p f} (h : Keeps a b) : R a b := ⟨h.grow, fun _ => h⟩
  have refl : ∀ a, R a a := fun a => of_keeps (.refl a)
  have trans : ∀ {a b d}, R a b → R b d → R a d :=
    fun h h' => ⟨h.1.trans h'.1, fun g => (h.2 g).trans (h'.2 g)⟩
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := processOperations_folds_of R refl trans
    (fun h => of_keeps (.same fun e => deposit_departureQueues e h))
    (fun h => of_keeps (keeps_initiateValidatorExit (processVoluntaryExit_initiates h)))
    (fun h => of_keeps (.same fun e => credentials_departureQueues e h))
    (fun {_ _ _ el} h => ⟨appends_executionRequests h, fun g => absurd g
      (Nat.not_le_of_lt el.2)⟩) ok
  exact trans (foldlM_ok_rel R refl trans (fun _ _ _ h =>
    of_keeps (keeps_slashValidator (slashValidator_of_processProposerSlashing h))) h1) <|
    trans (foldlM_ok_rel R refl trans (fun _ _ _ h => foldlM_slashIfSlashable_rel R refl trans
      (fun _ _ x => of_keeps (keeps_slashValidator x))
      (foldlM_slashIfSlashable_of_processAttesterSlashing h)) h2) <|
    trans (foldlM_ok_rel R refl trans (fun _ _ _ h =>
      of_keeps (.same fun e => attestation_departureQueues e h)) h3) h4

/-! ## Slots -/

private theorem keepsEpochFrameLaws : EpochFrameLaws (@Keeps p f) where
  refl := .refl
  trans := .trans
  setValidatorAt := fun h _ _ _ _ _ => .same fun e => departureQueues_setValidatorAt e h
  increaseBalance := fun h => .same fun e => departureQueues_increase e h
  decreaseBalance := fun h => .same fun e => departureQueues_decrease e h
  initiateValidatorExit := keeps_initiateValidatorExit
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
private theorem keeps_advanceSlot (el : .altair ≤ f) (ok : advanceSlot c K s = .ok t) :
    Keeps s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, ce⟩ := processSlot_ok run.cachedOk
  have a : Keeps s run.cached := by rw [ce]; exact .same fun _ => rfl
  have z : Keeps run.epoched run.result := .same fun _ => rfl
  refine a.trans (.trans ?_ z)
  obtain ⟨_, h⟩ | ⟨_, h⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [processEpoch_of_altair el] at h
    obtain ⟨j, r, jo, h1, h2⟩ := keepsEpochFrameLaws.processEpochAltair_rotationSplit
      (fun _ ok => by rw [processBuilderPendingPayments_eq ok]; exact .same fun _ => rfl) h
    exact (Keeps.same fun e => justification_departureQueues e jo).trans <| h1.trans <|
      (show Keeps r (processParticipationFlagUpdates r el) from .same fun _ => rfl).trans h2
  · rw [h]; exact .refl _
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-! ## One block -/

/-- The most queued entries that one payload pays before Gloas, called `c`.

The Electra beacon chain specification sets this limit in `get_pending_partial_withdrawals`.

The `- 1` leaves at least one place for the validator sweep after it. -/
private abbrev partialPlaces (p : Preset) : ℕ :=
  -- On mainnet `min(2^3, 2^4 - 1) = 8`: Electra §Presets, Withdrawals processing.
  --
  -- The Capella specification sets `2^4` in §Presets, Execution.
  min p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1)

/-- The first `k` entries are due and processed in order after `start` prior withdrawals.

The cursor advances by one for each eligible entry and stays put for a dropped entry.

Positions past the end of the queue are unconstrained. -/
def PaysQueuePrefixFrom (s : BeaconState p f) (el : .pectra ≤ f) (W : Array Withdrawal)
    (start k : ℕ) : Prop :=
  ∃ J : ℕ → ℕ, J 0 = start ∧ ∀ n < k, ∀ x : PendingPartialWithdrawal,
    -- Entry `n` of the queue is `x`.
    (s.pendingPartialWithdrawals el).data.toList[n]? = some x →
    -- It is withdrawable at the current epoch.
    x.withdrawableEpoch ≤ getCurrentEpoch s ∧ ∃ (v : Validator) (b : Gwei),
      -- Its validator is `v`, with balance `b` after the earlier withdrawals of the payload.
      getValidator s x.validatorIndex = .ok v ∧
      getBalanceAfterWithdrawals s x.validatorIndex (W.extract 0 (J n)) = .ok b ∧
      if isEligibleForPartialWithdrawals p v b = true then
        -- Withdrawal `J n` pays it `min(b - MIN_ACTIVATION_BALANCE, amount)` at its address.
        J (n + 1) = J n + 1 ∧ ∃ w, W[J n]? = some w ∧ w.validatorIndex = x.validatorIndex ∧
          w.address = credentialAddress v.withdrawalCredentials ∧
          w.amount = min (b - p.MIN_ACTIVATION_BALANCE) x.amount
      -- Otherwise it is dropped with no withdrawal.
      else J (n + 1) = J n

/-- The queue prefix processed from withdrawal zero, as a payload does before Gloas.

Positions past the end of the queue are unconstrained. -/
def PaysQueuePrefix (s : BeaconState p f) (el : .pectra ≤ f) (W : Array Withdrawal) (k : ℕ) :
    Prop :=
  PaysQueuePrefixFrom s el W 0 k

/-- The number of queued builder withdrawals that precede partials on a full parent. -/
def queuedBuilderCharges (s : BeaconState p f) : ℕ :=
  if g : .glamsterdam ≤ f then
    -- The Gloas beacon chain specification caps them at one place below the payload limit.
    min (s.builderPendingWithdrawals g).data.size (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1)
  else 0

/-- Places for partials after the queued builder charges, reserving one for the validator sweep. -/
def partialWithdrawalPlaces (s : BeaconState p f) : ℕ :=
  -- The Gloas beacon chain specification keeps the Electra sweep cap after the builder charges.
  min p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat
    (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 - queuedBuilderCharges s)

/-- The partials loop sees exactly the queued builder charges as prior withdrawals. -/
private theorem builderWithdrawals_size {g : .glamsterdam ≤ f} {prior : Array Withdrawal}
    {index start : WithdrawalIndex} {k : ℕ}
    (ok : getBuilderWithdrawals s g index #[] =
      .ok { withdrawals := prior, withdrawalIndex := start, processedCount := k }) :
    prior.size = queuedBuilderCharges s := by
  unfold getBuilderWithdrawals at ok
  simp only [bind_ok_iff, ensure_ok_iff] at ok
  obtain ⟨limit, sub, _, -, loop⟩ := ok
  have room := room_of_subChecked sub
  obtain ⟨-, paid, eq, pays⟩ := getBuilderWithdrawals_loop_front _ _ _ _ loop
  have len := congrArg List.length eq
  simp only [List.nil_append, Array.length_toList, pays.length_eq,
    List.length_take, Array.size_empty] at len
  simp only [queuedBuilderCharges, g, ↓reduceDIte]
  omega

/-- The payload reads at least the smaller of the due prefix length and the available places. -/
private theorem getExpectedWithdrawals_readsQueue {cap : .shapella ≤ f}
    -- The fork is Electra or later.
    (el : .pectra ≤ f)
    -- The expected withdrawals of the state are `e`.
    {e : ExpectedWithdrawals} (ok : getExpectedWithdrawals s cap = .ok e) :
    -- If the first `m` entries are due, it reads `m` of them or at least as many as the places.
    (∀ m ≤ (s.pendingPartialWithdrawals el).data.toList.length,
      (∀ w ∈ (s.pendingPartialWithdrawals el).data.toList.take m,
        w.withdrawableEpoch ≤ getCurrentEpoch s) →
      min m (partialWithdrawalPlaces s) ≤ e.processedPartialWithdrawalsCount.toNat) ∧
    -- Each entry read is paid or dropped after the queued builder withdrawals.
    PaysQueuePrefixFrom s el e.withdrawals (queuedBuilderCharges s)
      e.processedPartialWithdrawalsCount.toNat := by
  obtain ⟨prior, ps, start, _, h, z⟩ := getExpectedWithdrawals_partials el ok
  obtain ⟨bs, qs, cs, ss, i1, i2, i3, i4, k1, k2, k3, k4, W, -, B, B', Q, -⟩ :=
    getExpectedWithdrawals_parts ok
  -- The partials are read after the queued builder withdrawals, from the index they leave.
  obtain ⟨rfl, rfl⟩ : prior = bs ∧ start = i1 := by
    rcases z with ⟨g, rfl, rfl⟩ | ⟨g, _, builders⟩
    · obtain ⟨rfl, rfl⟩ := B' g
      exact ⟨rfl, rfl⟩
    · have E := Except.ok.inj (builders.symm.trans (B g))
      exact ⟨congrArg (·.withdrawals) E, congrArg (·.withdrawalIndex) E⟩
  obtain rfl : ps = qs := congrArg (·.withdrawals) (Except.ok.inj (h.symm.trans (Q el)))
  have size : prior.size = queuedBuilderCharges s := by
    by_cases g : .glamsterdam ≤ f
    · exact builderWithdrawals_size (B g)
    · obtain ⟨rfl, -⟩ := B' (Nat.lt_of_not_le g)
      simp only [queuedBuilderCharges, g, ↓reduceDIte, Array.size_empty]
  unfold getPendingPartialWithdrawals at h
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at h
  obtain ⟨room, ro, _, _, h⟩ := h
  refine ⟨fun m le due => ?_, ?_⟩
  · have r := loop_processed_ge _ _ _ _ m due le h
    have sub := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp ro)).2
    simp only [Array.size_empty, Nat.add_zero, Nat.zero_add] at r
    have roomEq : room.toNat = p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 := by
      simp at sub
      omega
    rw [← Nat.sub_min_sub_right, Nat.add_sub_cancel_left, roomEq, size] at r
    exact r
  · obtain ⟨-, J, j0, jr, h⟩ := loop_pays_entries _ _ _ _ h
    rw [W]
    -- Shift the payment cursor past the builders in the recorded list.
    refine ⟨fun i => prior.size + J i, by simp [j0, size], fun i hi x hx => ?_⟩
    obtain ⟨d, v, b, hv, hb, y⟩ := h i x hx (by simpa using hi)
    have le := jr i
    dsimp only at le hb y ⊢
    refine ⟨d, v, b, hv, ?_, ?_⟩
    · rw [Array.append_assoc, Array.append_assoc, Array.extract_append, Nat.zero_sub,
        Nat.add_sub_cancel_left, Array.extract_append, Nat.zero_sub, Nat.sub_eq_zero_of_le le]
      rw [Array.extract_eq_self_of_le (Nat.le_add_right _ _)]
      simpa using hb
    · split at y
      · rename_i eligible
        obtain ⟨j1, w, hw, r⟩ := y
        rw [ite_eq_left eligible]
        refine ⟨by rw [j1, Nat.add_assoc], w, ?_, r⟩
        rw [Array.append_assoc, Array.append_assoc, Array.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, Array.getElem?_append_left
            (Array.getElem?_eq_some_iff.mp hw).1, hw]
      · rename_i ineligible
        rw [ite_eq_right ineligible, y]

/-- One signed block before Gloas reads a prefix of the queue and only appends at the end. -/
private theorem applySignedBlock_queue {E : ExecutionEngine p f} {B : SignedBeaconBlock p f}
    -- The fork is between Electra and before Gloas.
    (el : .pectra ≤ f) (g : f < .glamsterdam)
    -- The signed block is accepted.
    (ok : applySignedBlock c K E s B true = .ok t) :
    -- Some intermediate state `u` drops `k` entries and then only grows into `t`.
    ∃ (k : ℕ) (u : BeaconState p f),
      (u.pendingPartialWithdrawals el).data.toList =
        (s.pendingPartialWithdrawals el).data.toList.drop k ∧
      -- The exit queue epoch is kept and the rest of the block only appends ordered entries.
      u.earliestExitEpoch el = s.earliestExitEpoch el ∧ Appends c u t ∧
      -- If the first `m` entries are due, at least `min m c` of them are read.
      (∀ m ≤ (s.pendingPartialWithdrawals el).data.toList.length,
        (∀ w ∈ (s.pendingPartialWithdrawals el).data.toList.take m,
          w.withdrawableEpoch ≤ getCurrentEpoch s) → min m (partialPlaces p) ≤ k) ∧
      -- The payload processes the entries read, in order.
      PaysQueuePrefix s el
        ((B.message.body.executionPayload ⟨Nat.le_trans (by decide) el, g⟩).withdrawals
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
  obtain ⟨h1, h2⟩ := getExpectedWithdrawals_readsQueue el eo
  have early : ¬ .glamsterdam ≤ f := Nat.not_le_of_lt g
  simp only [partialWithdrawalPlaces, queuedBuilderCharges, early, ↓reduceDIte, Nat.sub_zero]
    at h1 h2
  obtain ⟨-, -, ve⟩ := processEth1Data_eq (run.input.votedOk (Nat.lt_trans g (by decide)))
  obtain ⟨_, re⟩ := processRandao_eq run.input.revealedOk
  have G := (operations_queue run.operatedOk).1
  obtain ⟨_, se⟩ := processSyncAggregate_eq (run.syncedOk (Nat.le_trans (by decide) el))
  obtain ⟨_, _, he⟩ := processBlockHeader_eq ho
  generalize run.input.headed = h at *
  subst he
  refine ⟨e.processedPartialWithdrawalsCount.toNat,
    updatePendingPartialWithdrawals s el e.processedPartialWithdrawalsCount,
    updatePendingPartialWithdrawals_toList _ _ _, rfl, ?_, h1, ?_⟩
  · refine (Appends.same fun _ => ?_).trans (G.trans (.same fun _ => ?_))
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

/-! ## The order of the queue along a run

A request joins the end of the queue, at an epoch after the end of the exit queue.

That end never moves back, so the queue stays sorted by withdrawable epoch.

So once an entry is due, every entry ahead of it is due too. -/

/-- Queue entries are ordered by withdrawable epoch and bounded by exit epoch plus delay. -/
private def QueueSorted (c : Config) (s : BeaconState p f) : Prop :=
  ∀ el : .pectra ≤ f,
    (s.pendingPartialWithdrawals el).data.toList.Pairwise
      (fun v w => v.withdrawableEpoch.toNat ≤ w.withdrawableEpoch.toNat) ∧
    ∀ w ∈ (s.pendingPartialWithdrawals el).data.toList, w.withdrawableEpoch.toNat ≤
      (s.earliestExitEpoch el).toNat + c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

private theorem QueueSorted.grow (o : QueueSorted c s) (g : Appends c s t) : QueueSorted c t := by
  intro el
  obtain ⟨o1, o2⟩ := o el
  obtain ⟨a, q, e, b, r⟩ := g el
  rw [q]
  refine ⟨List.pairwise_append.mpr ⟨o1, r, fun v hv w hw => (o2 v hv).trans (b w hw).1⟩, ?_⟩
  intro w m
  rcases List.mem_append.mp m with m | m
  · have := o2 w m; omega
  · exact (b w m).2

/-- Dropping a prefix of the queue with the end of the exit queue kept keeps the order. -/
private theorem QueueSorted.drop {el : .pectra ≤ f} {k : ℕ} (o : QueueSorted c s)
    (q : (t.pendingPartialWithdrawals el).data.toList =
      (s.pendingPartialWithdrawals el).data.toList.drop k)
    (e : t.earliestExitEpoch el = s.earliestExitEpoch el) : QueueSorted c t := fun el' => by
  obtain ⟨o1, o2⟩ := o el'
  rw [q, e]
  exact ⟨o1.sublist (List.drop_sublist _ _), fun w m => o2 w (List.mem_of_mem_drop m)⟩

/-- The upgrade to Electra starts with an empty queue. -/
private theorem upgradeToElectra_queue_empty {x : BeaconState p .dencun} {y : BeaconState p .pectra}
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

/-- One upgrade keeps the queue from Electra or enters Electra with an empty queue. -/
private theorem upgradeNext_queue {x : ForkedBeaconState p}
    {y : {y : ForkedBeaconState p // x.fork < y.fork}}
    -- The upgrade succeeds, into a fork from Electra on.
    (ok : upgradeNext c K x = .ok y) (el : .pectra ≤ y.val.fork) :
    -- Either it keeps the queue and the end of the exit queue,
    (∃ el' : .pectra ≤ x.fork, (y.val.state.pendingPartialWithdrawals el).data =
        (x.state.pendingPartialWithdrawals el').data ∧
      y.val.state.earliestExitEpoch el = x.state.earliestExitEpoch el') ∨
    -- or it enters Electra with an empty queue.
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
    exact .inr ⟨show Fork.dencun < .pectra by decide, upgradeToElectra_queue_empty h el⟩
  · obtain ⟨z, h, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact .inl ⟨show Fork.pectra ≤ .pectra by decide, rfl, rfl⟩
  · obtain ⟨_, h, rfl⟩ := ok
    obtain ⟨_, _, _, _, rfl, -⟩ := upgradeToGloas_steps h
    exact .inl ⟨show Fork.pectra ≤ .fusaka by decide, rfl, rfl⟩
  · obtain ⟨_, h, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp h
    exact .inl ⟨show Fork.pectra ≤ .glamsterdam by decide, rfl, rfl⟩

private theorem queueSorted_processUpgrades {x y : ForkedBeaconState p}
    (ok : processUpgrades c K x = .ok y)
    (o : QueueSorted c x.state) : QueueSorted c y.state := by
  refine processUpgrades_induction
    (property := fun z => QueueSorted c z.state)
    (fun {x y} o ok => ?_) o ok
  intro el
  obtain ⟨el', q, e⟩ | ⟨-, q⟩ := upgradeNext_queue ok el
  · rw [q, e]; exact o el'
  · rw [q]; exact ⟨.nil, by simp⟩

/-- From Electra on the upgrades keep the queue and the end of the exit queue. -/
private theorem processUpgrades_queue_kept {x y : ForkedBeaconState p}
    -- The upgrades succeed, from Electra on.
    (ok : processUpgrades c K x = .ok y)
    (el : .pectra ≤ x.fork) (el' : .pectra ≤ y.fork) :
    -- The queue and the end of the exit queue stay.
    (y.state.pendingPartialWithdrawals el').data = (x.state.pendingPartialWithdrawals el).data ∧
      y.state.earliestExitEpoch el' = x.state.earliestExitEpoch el := by
  refine (processUpgrades_induction (property := fun z => .pectra ≤ z.fork ∧
    ∀ el' : .pectra ≤ z.fork,
    (z.state.pendingPartialWithdrawals el').data = (x.state.pendingPartialWithdrawals el).data ∧
      z.state.earliestExitEpoch el' = x.state.earliestExitEpoch el)
    (fun {a b} h ok => ⟨Nat.le_trans h.1 (Nat.le_of_lt b.property), fun e => ?_⟩)
    ⟨el, fun _ => ⟨rfl, rfl⟩⟩ ok).2 el'
  obtain ⟨e', q, r⟩ | ⟨l, -⟩ := upgradeNext_queue ok e
  · have := h.2 e'
    exact ⟨q.trans this.1, r.trans this.2⟩
  · exact absurd h.1 (Nat.not_le_of_lt l)

/-- A slot step preserves queue order across upgrades. -/
private theorem advanceSlotAcross_queue {x y : ForkedBeaconState p}
    -- The slot step succeeds.
    (ok : advanceSlotAcross c K x = .ok y) :
    -- It keeps the queue sorted.
    (QueueSorted c x.state → QueueSorted c y.state) ∧
    -- From Electra it keeps the queue and never moves the end of the exit queue back.
    ∀ (el : .pectra ≤ x.fork) (el' : .pectra ≤ y.fork),
      (y.state.pendingPartialWithdrawals el').data = (x.state.pendingPartialWithdrawals el).data ∧
      (x.state.earliestExitEpoch el).toNat ≤ (y.state.earliestExitEpoch el').toNat := by
  obtain ⟨m, h, w⟩ := bind_ok_iff.mp ok
  refine ⟨fun o => queueSorted_processUpgrades w ?_, fun el el' => ?_⟩
  · by_cases al : .altair ≤ x.fork
    · exact o.grow (keeps_advanceSlot al h).grow
    · exact fun el => absurd (Nat.le_trans (by decide) el) al
  · obtain ⟨a, b⟩ := processUpgrades_queue_kept w el el'
    obtain ⟨a', b'⟩ := keeps_advanceSlot (Nat.le_trans (by decide) el) h el
    exact ⟨a.trans a', by rw [b]; exact b'⟩

/-! ## Gloas blocks -/

/-- Places for partial withdrawals in a Gloas step, zero for slots and empty parents. -/
def Step.partialWithdrawalCapacity {x y : ForkedBeaconState p} : Step c K x y → ℕ
  | .slot _ => 0
  | .block (fork := f) (before := s) E B current ok =>
    if g : .glamsterdam ≤ f then
      if (Step.block E B current ok).onFullParent then
        -- Settlement can add a builder charge before this very sweep.
        match processParentExecutionPayload c K s g B.message.body with
        | .ok parented => partialWithdrawalPlaces parented
        -- A failed parent step cannot occur in an accepted block.
        | .error _ => 0
      else 0
    else 0

/-- On mainnet a block on a full parent offers `min(8, 15 - b)` places for `b` builder charges.

The charges count after the parent settles; any other block offers none. -/
theorem Step.partialWithdrawalCapacity_block_mainnet
    -- The block runs under the mainnet preset from Gloas on.
    {s t : BeaconState .mainnet f} {E : ExecutionEngine .mainnet f}
    {B : SignedBeaconBlock .mainnet f}
    -- Gloas introduces the parent payload step.
    (g : .glamsterdam ≤ f)
    -- No upgrade is due.
    (current : upgradeDue c { fork := f, state := s } = false)
    -- The signed block is accepted.
    (ok : applySignedBlock c K E s B true = .ok t) :
    -- The block first settles the parent.
    ∃ parented, processParentExecutionPayload c K s g B.message.body = .ok parented ∧
      -- Only a full parent offers places, after charging its updated builder queue.
      (Step.block E B current ok).partialWithdrawalCapacity =
        if (Step.block E B current ok).onFullParent then
          -- Electra sets `2^3` in §Presets, Withdrawals processing.
          --
          -- Capella sets `2^4` in §Presets, Execution, and one place stays for the validator sweep.
          min 8 (15 - queuedBuilderCharges parented) else 0 := by
  obtain ⟨sr, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨parented, _, _, _, parentOk, -⟩ :=
    payloadExpectedWithdrawals_processBlock g sr.processedOk
  refine ⟨parented, parentOk, ?_⟩
  simp only [Step.partialWithdrawalCapacity, g, ↓reduceDIte, parentOk]
  rfl

/-- The number of entries removed in a Gloas step, including those dropped without payment. -/
def Step.partialsProcessed {x y : ForkedBeaconState p} : Step c K x y → ℕ
  | .slot _ => 0
  | .block (fork := f) (before := s) (after := t) _ B _ _ =>
    if g : .glamsterdam ≤ f then
      -- New requests join before withdrawals, so compare with the queue after the parent.
      match processParentExecutionPayload c K s g B.message.body with
      | .ok parented =>
        let el : .pectra ≤ f := Nat.le_trans (by decide) g
        (parented.pendingPartialWithdrawals el).data.size -
          (t.pendingPartialWithdrawals el).data.size
      | .error _ => 0
    else 0

/-- The places offered to partial withdrawals along the Gloas part of a run. -/
def Run.partialWithdrawalCapacity {x y : ForkedBeaconState p} : Run c K x y → ℕ
  | .nil => 0
  | .snoc pre step => pre.partialWithdrawalCapacity + step.partialWithdrawalCapacity

/-- The number of entries read along the Gloas part of a run, counting equal entries apart. -/
def Run.partialsProcessed {x y : ForkedBeaconState p} : Run c K x y → ℕ
  | .nil => 0
  | .snoc pre step => pre.partialsProcessed + step.partialsProcessed

/-- In Gloas, the steps after withdrawals keep the queue and cannot lower the exit epoch. -/
private theorem keeps_afterWithdrawals {g : .glamsterdam ≤ f} {B : BeaconBlockBody p f}
    {n : Slot} {a b d e : BeaconState p f}
    -- The bid follows the withdrawal step.
    (bid : processExecutionPayloadBid c K s g (B.signedExecutionPayloadBid g) = .ok a)
    -- The reveal updates the randomness.
    (reveal : processRandao c K a B = .ok b)
    -- Before Heze the block votes on the deposit contract.
    (vote : ∀ before : f < .heze, processEth1Data before b B = .ok d)
    -- From Heze no vote changes the state.
    (skipped : .heze ≤ f → d = b)
    -- The operations read the parent slot.
    (ops : processOperations c K d B n = .ok e)
    -- The sync aggregate gives the final state.
    (sync : processSyncAggregate c K e (Nat.le_trans (by decide) g)
      (B.syncAggregate (Nat.le_trans (by decide) g)) = .ok t) :
    -- The queue is unchanged from the withdrawal output to the final state.
    Keeps s t := by
  refine Keeps.trans (.same fun el => ?_) (((operations_queue ops).2 g).trans (.same fun _ => ?_))
  · obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq bid
    obtain ⟨_, rfl⟩ := processRandao_eq reveal
    by_cases early : f < .heze
    · have same := congrArg (departureQueues el) (processEth1Data_eq (vote early)).2.2
      exact same
    · rw [skipped (Nat.le_of_not_lt early)]
      rfl
  · rw [(processSyncAggregate_eq sync).choose_spec]
    rfl

/-- A Gloas block appends only while processing its parent, then reads a prefix of the queue. -/
private theorem gloas_block_queue {E : ExecutionEngine p f} {B : SignedBeaconBlock p f}
    -- No upgrade is due at the start of this Gloas block.
    (g : .glamsterdam ≤ f) (current : upgradeDue c { fork := f, state := s } = false)
    -- The signed block succeeds with the state root checked.
    (ok : applySignedBlock c K E s B true = .ok t)
    -- The queue starts in order.
    (sorted : QueueSorted c s) :
    -- The queue exists from Electra.
    let el : .pectra ≤ f := Nat.le_trans (by decide) g
    -- The step keeps the accepted block and its inputs.
    let step := Step.block E B current ok
    -- The queue stays in order.
    QueueSorted c t ∧
    -- The withdrawals read the state after the parent and header.
    ∃ parented headed, processParentExecutionPayload c K s g B.message.body = .ok parented ∧
      -- The header step then gives the state that the withdrawals read.
      processBlockHeader parented B.message = .ok headed ∧
      -- Only the parent appends.
      (∃ a, (headed.pendingPartialWithdrawals el).data.toList =
        (s.pendingPartialWithdrawals el).data.toList ++ a) ∧
      -- The block drops exactly the entries it reads.
      (t.pendingPartialWithdrawals el).data.toList =
        (headed.pendingPartialWithdrawals el).data.toList.drop step.partialsProcessed ∧
      -- Each due entry is read or advances by at least the capacity of the step.
      (∀ l w, (headed.pendingPartialWithdrawals el).data.toList[l]? = some w →
        w.withdrawableEpoch ≤ getCurrentEpoch s →
        min (l + 1) step.partialWithdrawalCapacity ≤ step.partialsProcessed) ∧
      -- A nonempty read is on a full parent and uses the recorded list.
      (0 < step.partialsProcessed → step.onFullParent = true ∧
        PaysQueuePrefixFrom headed el (t.payloadExpectedWithdrawals g).data
          (queuedBuilderCharges headed) step.partialsProcessed) := by
  intro el step
  obtain ⟨sr, rfl⟩ := applySignedBlock_steps ok
  have computed := sr.processedOk
  obtain ⟨parented, headed, withdrawn, _, _, _, _, payload, parentOk, header, withdrawals,
    bid, reveal, vote, skipped, ops, sync⟩ := processBlock_gloas_ok g computed
  have rest := keeps_afterWithdrawals bid reveal vote skipped ops sync
  obtain ⟨_, _, he⟩ := processBlockHeader_eq header
  have front : Appends c s headed := (appends_parent parentOk).trans
    (.same fun _ => by rw [he]; rfl)
  have ordered := sorted.grow front
  obtain ⟨a, append, -⟩ := front el
  have epoch : getCurrentEpoch headed = getCurrentEpoch s := by
    unfold getCurrentEpoch
    rw [he]
    exact congrArg (fun slot => computeEpochAtSlot p slot)
      (payloadInputs_processParentExecutionPayload parentOk).slot
  have full : step.onFullParent = true ↔ isParentBlockFull headed g = true := by
    simp only [step, Step.onFullParent, g, ↓reduceDIte, decide_eq_true_eq]
    exact (isParentBlockFull_iff_of_processBlock computed parentOk header).symm
  have capacity : step.partialWithdrawalCapacity =
      if step.onFullParent then partialWithdrawalPlaces headed else 0 := by
    simp only [step, Step.partialWithdrawalCapacity, g, ↓reduceDIte, parentOk, he]
    rfl
  have count : step.partialsProcessed = (headed.pendingPartialWithdrawals el).data.size -
      (withdrawn.pendingPartialWithdrawals el).data.size := by
    simp only [step, Step.partialsProcessed, g, ↓reduceDIte, parentOk, (rest el).1, he]
  rcases withdrawals_departureQueues el withdrawals with ⟨yes, expected, found, paid⟩ |
    ⟨g', no, same⟩
  · have onFull := full.mpr (yes g)
    have drop : (withdrawn.pendingPartialWithdrawals el).data.toList =
        (headed.pendingPartialWithdrawals el).data.toList.drop
          expected.processedPartialWithdrawalsCount.toNat :=
      (congrArg Array.toList (congrArg (·.2.2.2.2) paid)).trans
        (updatePendingPartialWithdrawals_toList _ _ _)
    have reads : step.partialsProcessed = expected.processedPartialWithdrawalsCount.toNat := by
      have len := congrArg List.length drop
      simp only [Array.length_toList, List.length_drop] at len
      have bound := (getExpectedWithdrawals_bounds found).2.2.1 el
      omega
    have after := ordered.drop drop (congrArg Prod.fst paid)
    obtain ⟨lower, pays⟩ := getExpectedWithdrawals_readsQueue el found
    refine ⟨after.grow rest.grow, parented, headed, parentOk, header, ⟨a, append⟩,
      by rw [(rest el).1, reads, drop], fun l w atPos due => ?_, fun _ => ⟨onFull, ?_⟩⟩
    · rw [capacity, ite_eq_left onFull, reads]
      apply lower _ (List.getElem?_eq_some_iff.mp atPos).1
      -- Every earlier entry is due too, including entries at the same epoch.
      intro v hv
      obtain ⟨j, hj, eq⟩ := List.mem_take_iff_getElem.mp hv
      rw [epoch]
      refine UInt64.le_trans ?_ due
      rw [← (List.getElem?_eq_some_iff.mp atPos).2, ← eq]
      rcases Nat.lt_or_eq_of_le (show j ≤ l by omega) with lt | rfl
      · exact UInt64.le_iff_toNat_le.mpr (List.pairwise_iff_getElem.mp (ordered el).1 j l _ _ lt)
      · exact UInt64.le_refl _
    · -- Both decompositions read the same state and therefore the same withdrawals.
      obtain ⟨_, _, _, _, p', h', w', -, -, recorded⟩ :=
        payloadExpectedWithdrawals_processBlock g computed
      cases p'.symm.trans parentOk
      cases h'.symm.trans header
      obtain ⟨_, found', -, charged⟩ := processWithdrawals_recorded g (yes g) w'
      cases found'.symm.trans found
      rw [reads, recorded, charged]
      exact pays
  · have empty : step.onFullParent = false := by
      exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion (no.symm.trans (full.mp h))
    subst withdrawn
    have zero : step.partialsProcessed = 0 := count.trans (Nat.sub_self _)
    exact ⟨ordered.grow rest.grow, parented, headed, parentOk, header, ⟨a, append⟩,
      by rw [(rest el).1, zero, List.drop_zero], by simp [capacity, empty], by simp [zero]⟩

/-- Along every run from genesis the queue is in order, including through the Gloas upgrade. -/
private theorem Run.queueSorted {g x : ForkedBeaconState p} (gen : Genesis c K g)
    (run : Run c K g x) : QueueSorted c x.state := by
  induction run with
  | nil => exact fun el => absurd el (by rw [gen.phase0]; decide)
  | @snoc x y pre st ih =>
    cases st with
    | slot ok => exact (advanceSlotAcross_queue ok).1 ih
    | @block f a b E B due ok =>
      by_cases gl : .glamsterdam ≤ f
      · exact (gloas_block_queue gl due ok ih).1
      by_cases el : .pectra ≤ f
      · obtain ⟨k, u, q, e, g, -, -⟩ := applySignedBlock_queue el (Nat.lt_of_not_le gl) ok
        exact (ih.drop q e).grow g
      · exact fun e => absurd e el
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks}

/-! ## An entry along a run -/

/-- Some block of the run reads, processes and removes entry `i` of `Q`. -/
private def EntryServed {x y : ForkedBeaconState p} (run : Run c K x y)
    (Q : List PendingPartialWithdrawal) (i : ℕ) : Prop :=
  ∃ (f : Fork) (h : .pectra ≤ f ∧ f < .glamsterdam) (s t : BeaconState p f)
    (E : ExecutionEngine p f) (B : SignedBeaconBlock p f) (due : upgradeDue c ⟨f, s⟩ = false)
    (ok : applySignedBlock c K E s B true = .ok t) (l k : ℕ) (a a' : List PendingPartialWithdrawal),
    run.Contains (.block E B due ok) ∧ l ≤ i ∧ l < k ∧
    (s.pendingPartialWithdrawals h.1).data.toList = Q.drop (i - l) ++ a ∧
    (t.pendingPartialWithdrawals h.1).data.toList =
      (s.pendingPartialWithdrawals h.1).data.toList.drop k ++ a' ∧
    PaysQueuePrefix s h.1
      ((B.message.body.executionPayload ⟨Nat.le_trans (by decide) h.1, h.2⟩).withdrawals
        (Nat.le_trans (by decide) h.1)).data k

private theorem getElem?_drop_append {Q a : List PendingPartialWithdrawal} {i l : ℕ}
    {w : PendingPartialWithdrawal}
    (h : Q[i]? = some w) (le : l ≤ i) : (Q.drop (i - l) ++ a)[l]? = some w := by
  have := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop,
    show i - l + l = i by omega, h]

private theorem drop_append_drop {Q a b : List PendingPartialWithdrawal} {i l k : ℕ}
    (hi : i < Q.length)
    (le : l ≤ i) (hk : k ≤ l) :
    (Q.drop (i - l) ++ a).drop k ++ b = Q.drop (i - (l - k)) ++ (a ++ b) := by
  rw [List.drop_append_of_le_length (by simp; omega), List.drop_drop, List.append_assoc,
    show i - l + k = i - (l - k) by omega]

/-- Along a run, a queued entry due at the start is served, or moves up `c` places per block. -/
private theorem Run.entry_served_or_advanced {x y : ForkedBeaconState p}
    -- The run from `x` to `y` stays between Electra and before Gloas.
    (run : Run c K x y) (el : .pectra ≤ x.fork) (el' : .pectra ≤ y.fork) (g : y.fork < .glamsterdam)
    -- The queue at `x` satisfies the ordering invariant.
    (o : QueueSorted c x.state)
    {i : ℕ} {w : PendingPartialWithdrawal}
    -- Entry `w` sits at index `i` at state `x`.
    (h : (x.state.pendingPartialWithdrawals el).data.toList[i]? = some w) :
    -- Either a block in the run serves entry `i`,
    EntryServed run (x.state.pendingPartialWithdrawals el).data.toList i ∨
    -- or the ordering invariant holds and entry `i` remains at index `l ≤ i`,
    QueueSorted c y.state ∧ ∃ l ≤ i, ∃ a, (y.state.pendingPartialWithdrawals el').data.toList =
        (x.state.pendingPartialWithdrawals el).data.toList.drop (i - l) ++ a ∧
      -- and if it is due at `x`, it has moved up at least `c` places per block.
      (w.withdrawableEpoch ≤ getCurrentEpoch x.state →
        l + partialPlaces p * run.blockCount ≤ i) := by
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
      obtain ⟨o', s⟩ := advanceSlotAcross_queue ok
      exact .inr ⟨o' oz, l, le, a, by rw [(s em el').1, q], by simpa [Run.blockCount] using n⟩
    | @block f s t E B due ok =>
      obtain ⟨k, u, qu, eu, gr, rd, py⟩ := applySignedBlock_queue em g ok
      obtain ⟨b, qt, -, -, -⟩ := gr em
      have hl : (s.pendingPartialWithdrawals em).data.toList[l]? = some w := by
        rw [show (s.pendingPartialWithdrawals em).data.toList = _ from q]
        exact getElem?_drop_append h le
      by_cases lk : l < k
      · exact .inl ⟨f, ⟨em, g⟩, s, t, E, B, due, ok, l, k, a, b, .last pre _, le, lk, q,
          by rw [qt, qu], py⟩
      · refine .inr ⟨?_, l - k, by omega, a ++ b, ?_, fun d => ?_⟩
        · exact (oz.drop qu eu).grow gr
        · change (t.pendingPartialWithdrawals em).data.toList = _
          rw [qt, qu, show (s.pendingPartialWithdrawals em).data.toList = _ from q]
          exact drop_append_drop hi le (by omega)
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

/-! ## The results -/

/-- Along a run from genesis, from Electra on, the queue is sorted by due epoch.

So no withdrawable entry waits behind one that is not yet withdrawable. -/
theorem Run.pendingPartialWithdrawals_sorted
    {preset : Preset} {config : Config} {checks : SignatureChecks} {g x : ForkedBeaconState preset}
    -- The run starts from a genesis state and reaches `x`.
    (genesis : Genesis config checks g) (run : Run config checks g x)
    -- State `x` is at Electra or later.
    (electra : .pectra ≤ x.fork) :
    -- Each entry is withdrawable no later than every entry behind it.
    (x.state.pendingPartialWithdrawals electra).data.toList.Pairwise
      (fun v w => v.withdrawableEpoch ≤ w.withdrawableEpoch) :=
  ((Run.queueSorted genesis run) electra).1.imp UInt64.le_iff_toNat_le.mpr

/-- Along a run from genesis, from Electra on, each queued entry has a due bound.

It is due by the end of the exit queue plus `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`. -/
theorem Run.pendingPartialWithdrawal_withdrawableEpoch_le
    {preset : Preset} {config : Config} {checks : SignatureChecks} {g x : ForkedBeaconState preset}
    -- The run starts from a genesis state and reaches `x`.
    (genesis : Genesis config checks g) (run : Run config checks g x)
    -- State `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- Entry `w` is in the queue at `x`.
    {w : PendingPartialWithdrawal} (queued : w ∈ (x.state.pendingPartialWithdrawals electra).data) :
    -- Its withdrawable epoch is at most the end of the exit queue plus the delay.
    w.withdrawableEpoch.toNat ≤ (x.state.earliestExitEpoch electra).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat :=
  ((Run.queueSorted genesis run) electra).2 w (Array.mem_toList_iff.mpr queued)

/-- From Electra to before Gloas, a due queued partial withdrawal is processed by a deadline.

Let `c` be `min(MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP, MAX_WITHDRAWALS_PER_PAYLOAD - 1)`.

With `i` entries ahead and `n` blocks after it is due, `i < c * n` makes a block read it.

It pays the entry up to the excess balance if its validator is still eligible, else drops it. -/
theorem pendingPartialWithdrawal_processed_by_deadline
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {g x m y : ForkedBeaconState preset}
    -- The run starts from a genesis state.
    (genesis : Genesis config checks g)
    -- The run reaches state `x` from genesis.
    (before : Run config checks g x)
    -- The run advances from `x` to `m`, where the entry is due.
    (wait : Run config checks x m)
    -- The run advances from `m` to `y`.
    (run : Run config checks m y)
    -- State `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- State `y` is before Gloas.
    (early : y.fork < .glamsterdam)
    {i : ℕ} {w : PendingPartialWithdrawal}
    -- Entry `w` sits at position `i` in the queue at `x`, counted from zero.
    (queued : (x.state.pendingPartialWithdrawals electra).data.toList[i]? = some w)
    -- Entry `w` is withdrawable at state `m`.
    (due : w.withdrawableEpoch ≤ getCurrentEpoch m.state)
    -- The `i` entries ahead of `w` at `x` are fewer than `c` times the blocks from `m` to `y`.
    (blocks : i <
      min preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat
        (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.blockCount) :
    -- Some accepted block from `x` to `y`, before Gloas, processes `w`.
    ∃ (f : Fork) (h : .pectra ≤ f ∧ f < .glamsterdam) (s t : BeaconState preset f)
      (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (current : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t)
      (l k : ℕ) (a a' : List PendingPartialWithdrawal),
      -- The block step appears in the run from `x` to `y`.
      (wait.append run).Contains (.block engine signed current ok) ∧
      -- Entry `w` has moved up to position `l ≤ i`, among the `k` entries that the block reads.
      l ≤ i ∧ l < k ∧ (s.pendingPartialWithdrawals h.1).data.toList[l]? = some w ∧
      -- The queue before the block is the queue at `x` from position `i - l`, then new entries.
      (s.pendingPartialWithdrawals h.1).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList.drop (i - l) ++ a ∧
      -- The queue after the block drops the `k` entries read and appends new ones.
      (t.pendingPartialWithdrawals h.1).data.toList =
        (s.pendingPartialWithdrawals h.1).data.toList.drop k ++ a' ∧
      -- The payload processes the `k` entries read, in order.
      PaysQueuePrefix s h.1 ((signed.message.body.executionPayload
        ⟨Nat.le_trans (by decide) h.1, h.2⟩).withdrawals
          (Nat.le_trans (by decide) h.1)).data k := by
  have em : .pectra ≤ m.fork := Nat.le_trans electra (fork_le_of_chainSteps wait.chainSteps)
  have ey : .pectra ≤ y.fork := Nat.le_trans em (fork_le_of_chainSteps run.chainSteps)
  have gm : m.fork < .glamsterdam :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) early
  have o := Run.queueSorted genesis before
  rcases Run.entry_served_or_advanced wait electra em gm o queued with
    ⟨f, h, s, t, E, B, d, ok, l, k, a, a', c, l1, lk, qs, r⟩ | ⟨om, l1, le, a1, q1, -⟩
  · exact ⟨f, h, s, t, E, B, d, ok, l, k, a, a', (Run.contains_append _ _ _).mpr (.inl c), l1,
      lk, by rw [qs]; exact getElem?_drop_append queued l1, qs, r⟩
  rcases Run.entry_served_or_advanced run em ey early om (w := w) (i := l1)
      (by rw [q1]; exact getElem?_drop_append queued le) with
    ⟨f, h, s, t, E, B, d, ok, l, k, a, a', c, l2, lk, qs, r⟩ | ⟨-, l, -, a, -, n⟩
  · have z : (s.pendingPartialWithdrawals h.1).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList.drop (i - l) ++ (a1 ++ a) := by
      rw [qs, q1, drop_append_drop (List.getElem?_eq_some_iff.mp queued).1 le (by omega),
        show l1 - (l1 - l) = l by omega]
    exact ⟨f, h, s, t, E, B, d, ok, l, k, a1 ++ a, a', (Run.contains_append _ _ _).mpr (.inr c),
      l2.trans le, lk, by rw [z]; exact getElem?_drop_append queued (l2.trans le), z, r⟩
  · have := n due
    simp only [partialPlaces] at this
    omega
end

section
open EthLib.Base
variable {p : Preset} {c : Config} {K : SignatureChecks} {g x y : ForkedBeaconState p}

/-! ## The Gloas deadline -/

/-- Given `w` at position `i` of the initial queue, a block on a full parent reads that occurrence.

The number of entries read before this block fixes the position even for duplicate entries. -/
def Run.ProcessesPartialWithdrawal (run : Run c K x y) (gl : .glamsterdam ≤ x.fork)
    (i : ℕ) (w : PendingPartialWithdrawal) : Prop :=
  ∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState p f)
    (E : ExecutionEngine p f) (B : SignedBeaconBlock p f)
    (current : upgradeDue c { fork := f, state := s } = false)
    (ok : applySignedBlock c K E s B true = .ok t)
    (pre : Run c K x { fork := f, state := s }) (tail : Run c K { fork := f, state := t } y),
    let step := Step.block E B current ok
    let el : .pectra ≤ f := Nat.le_trans (by decide) h
    -- The run splits around this accepted block on a full parent.
    run = (pre.snoc step).append tail ∧ step.onFullParent = true ∧
    -- The parent and header give the state that the withdrawals read.
    ∃ parented headed l a, processParentExecutionPayload c K s h B.message.body = .ok parented ∧
      processBlockHeader parented B.message = .ok headed ∧
      -- Capacity had not yet passed the initial position before this block.
      pre.partialWithdrawalCapacity ≤ i ∧
      -- Earlier reads account for the shift to position `l` in the prefix read here.
      pre.partialsProcessed + l = i ∧ l < step.partialsProcessed ∧
      (headed.pendingPartialWithdrawals el).data.toList[l]? = some w ∧
      -- The original suffix still precedes all later arrivals.
      (headed.pendingPartialWithdrawals el).data.toList =
        (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) gl)).data.toList.drop
          pre.partialsProcessed ++ a ∧
      -- The block removes this prefix and records its payments after the queued builder charges.
      (t.pendingPartialWithdrawals el).data.toList =
        (headed.pendingPartialWithdrawals el).data.toList.drop step.partialsProcessed ∧
      PaysQueuePrefixFrom headed el (t.payloadExpectedWithdrawals h).data
        (queuedBuilderCharges headed) step.partialsProcessed

/-- A due entry is read or advances by at least the accumulated capacity. -/
private theorem Run.processed_or_advanced (run : Run c K x y) (gl : .glamsterdam ≤ x.fork)
    -- The queue starts in order.
    (sorted : QueueSorted c x.state) {i : ℕ} {w : PendingPartialWithdrawal}
    -- The entry at position `i` is already due.
    (queued : (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) gl)).data.toList[i]? =
      some w) (due : w.withdrawableEpoch ≤ getCurrentEpoch x.state) :
    -- The run reads this occurrence,
    run.ProcessesPartialWithdrawal gl i w ∨
    -- or the queue stays in order with the entry still in its original suffix.
    QueueSorted c y.state ∧ run.partialWithdrawalCapacity ≤ run.partialsProcessed ∧
      run.partialsProcessed ≤ i ∧ ∃ a, (y.state.pendingPartialWithdrawals
        (Nat.le_trans (by decide)
          (Nat.le_trans gl (fork_le_of_chainSteps run.chainSteps)))).data.toList =
        (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) gl)).data.toList.drop
          run.partialsProcessed ++ a := by
  have hi := (List.getElem?_eq_some_iff.mp queued).1
  induction run with
  | nil => exact .inr ⟨sorted, le_rfl, Nat.zero_le _, [], by simp [Run.partialsProcessed]⟩
  | @snoc z y pre step ih =>
    have gz : .glamsterdam ≤ z.fork := Nat.le_trans gl (fork_le_of_chainSteps pre.chainSteps)
    rcases ih with ⟨f, h, s, t, E, B, d, ok, first, tail, eq, r⟩ |
      ⟨order, cap, le, old, queue⟩
    · exact .inl ⟨f, h, s, t, E, B, d, ok, first, tail.snoc step, by rw [eq, Run.append], r⟩
    have now := UInt64.le_trans due (currentEpoch_le_of_chainSteps pre.chainSteps)
    cases step with
    | slot ok =>
      obtain ⟨kept, same⟩ := advanceSlotAcross_queue ok
      refine .inr ⟨kept order, cap, le, old, ?_⟩
      rw [(same (Nat.le_trans (by decide) gz) _).1]
      exact queue
    | @block f s t E B d ok =>
      let el : .pectra ≤ f := Nat.le_trans (by decide) gz
      let st := Step.block E B d ok
      obtain ⟨next, parented, headed, parentOk, header, ⟨more, joined⟩, drop, advance, pays⟩ :=
        gloas_block_queue gz d ok order
      have front : (headed.pendingPartialWithdrawals el).data.toList =
          (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) gl)).data.toList.drop
            pre.partialsProcessed ++ (old ++ more) := by
        rw [joined, show (s.pendingPartialWithdrawals el).data.toList = _ from queue,
          List.append_assoc]
      let l := i - pre.partialsProcessed
      have atPos : (headed.pendingPartialWithdrawals el).data.toList[l]? = some w := by
        rw [front, List.getElem?_append_left (by simp only [List.length_drop]; omega),
          List.getElem?_drop, Nat.add_sub_of_le le, queued]
      by_cases read : l < st.partialsProcessed
      · obtain ⟨full, paid⟩ := pays (Nat.lt_of_le_of_lt (Nat.zero_le _) read)
        exact .inl ⟨f, gz, s, t, E, B, d, ok, pre, .nil, rfl, full, parented, headed, l, _,
          parentOk, header, cap.trans le, Nat.add_sub_of_le le, read, atPos, front, drop, paid⟩
      · have lower := advance l w atPos now
        change min (l + 1) st.partialWithdrawalCapacity ≤ st.partialsProcessed at lower
        refine .inr ⟨next, Nat.add_le_add cap (show st.partialWithdrawalCapacity ≤
          st.partialsProcessed by omega), show pre.partialsProcessed + st.partialsProcessed ≤ i
          by omega, old ++ more, ?_⟩
        rw [drop, front, List.drop_append_of_le_length, List.drop_drop]
        · rfl
        · simp only [List.length_drop]
          change st.partialsProcessed ≤ _
          omega

/-- A Gloas run processes a due partial once the places left by builders exceed its position. -/
theorem pendingPartialWithdrawal_processed_of_capacity
    -- The run from genesis reaches Gloas.
    (genesis : Genesis c K g) (before : Run c K g x) (gl : .glamsterdam ≤ x.fork)
    -- The continuation starts at that state.
    (run : Run c K x y) {i : ℕ} {w : PendingPartialWithdrawal}
    -- Entry `w` is at zero-based position `i`.
    (queued : (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) gl)).data.toList[i]? =
      some w)
    -- The entry is due at the start of the continuation.
    (due : w.withdrawableEpoch ≤ getCurrentEpoch x.state)
    -- The places along the continuation exceed `i`; only blocks on full parents offer any.
    (capacity : i < run.partialWithdrawalCapacity) :
    -- A block reads the entry and records its withdrawal if eligible, dropping it otherwise.
    run.ProcessesPartialWithdrawal gl i w := by
  rcases run.processed_or_advanced gl (Run.queueSorted genesis before) queued due with
    served | ⟨-, lower, upper, -⟩
  · exact served
  · exact absurd (lower.trans upper) (Nat.not_le_of_lt capacity)
end

section
open EthLib.Base
variable {p : Preset} {c : Config} {K : SignatureChecks} {fork : Fork}
  {first last : BeaconState p fork}

/-! ## A bound from counts -/

/-- On a full parent, partials get the places the queue and new entries leave, up to the cap. -/
private theorem Step.le_partialWithdrawalCapacity_of_onFullParent (gloas : .glamsterdam ≤ fork)
    (step : Step c K { fork, state := first } { fork, state := last })
    (full : step.onFullParent = true) :
    min p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat
      (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 -
        ((first.builderPendingWithdrawals gloas).data.size +
          step.queuedBuilderWithdrawals.length)) ≤ step.partialWithdrawalCapacity := by
  cases step with
  | slot => contradiction
  | block engine block current ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨parented, _, _, _, parentOk, -⟩ :=
      payloadExpectedWithdrawals_processBlock gloas blockRun.processedOk
    -- The new entries are the suffix after the opening queue.
    simp only [Step.partialWithdrawalCapacity, Step.queuedBuilderWithdrawals, gloas, ↓reduceDIte,
      full, ↓reduceIte, parentOk, List.length_drop, Array.length_toList, partialWithdrawalPlaces,
      queuedBuilderCharges]
    omega

/-- Full parents leave places for partials after the builder queue and epoch payments.

A full parent has `L` places, one below the payload limit.

The sweep cap `P` loses at most `L - P` of them per `P` places offered. -/
private theorem Run.mul_fullParentCount_add_builderBacklog_le (gloas : .glamsterdam ≤ fork)
    -- The sweep reads at least one pending partial.
    (sweep : 0 < p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat)
    -- A payload has room for the payment of the parent and one more withdrawal.
    (payload : 2 ≤ p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- The continuation stays in one fork, Gloas or later.
    (run : Run c K { fork, state := first } { fork, state := last }) :
    -- Keep the final backlog on the left so that only charged entries count against the places.
    (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2) * run.fullParentCount +
        run.builderBacklog (first.builderPendingWithdrawals gloas).data.size ≤
      (first.builderPendingWithdrawals gloas).data.size +
        p.SLOTS_PER_EPOCH.toNat * ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) +
        run.partialWithdrawalCapacity +
        (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 -
            p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat) *
          (run.partialWithdrawalCapacity / p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat) := by
  generalize same : ({ fork, state := last } : ForkedBeaconState p) = target at run
  induction run generalizing last with
  | nil =>
    cases same
    simp [Run.fullParentCount, Run.builderBacklog, Run.partialWithdrawalCapacity]
  | @snoc middle _ pre step ih =>
    subst same
    -- Forks never decrease, so the last step starts in the same fork.
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      step.chainStep.fork_le (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, mid⟩ := middle
    have earlier := ih rfl
    -- A full parent adds at most one payment, an epoch boundary at most one per slot.
    have added := step.queuedBuilderWithdrawals_length_le gloas
    have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have finish := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    dsimp only at start finish
    -- Split the epochs of the run at the last step.
    have epochs : (getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat =
        ((getCurrentEpoch mid).toNat - (getCurrentEpoch first).toNat) +
          ((getCurrentEpoch last).toNat - (getCurrentEpoch mid).toNat) := by
      omega
    rw [Run.fullParentCount, Run.builderBacklog, Run.partialWithdrawalCapacity, epochs, Nat.mul_add,
      Nat.mul_add]
    -- The quotient by the cap never drops when the step adds places.
    have keep := Nat.mul_le_mul_left
      (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 - p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat)
      (Nat.div_le_div_right (c := p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat)
        (Nat.le_add_right pre.partialWithdrawalCapacity step.partialWithdrawalCapacity))
    cases full : step.onFullParent with
    | false =>
      rw [full, Bool.toNat_false] at added
      rw [Bool.toNat_false, Nat.mul_zero, Nat.mul_zero]
      omega
    | true =>
      have places := step.le_partialWithdrawalCapacity_of_onFullParent gloas full
      rw [pre.builderPendingWithdrawals_size_eq_builderBacklog] at places
      rw [full, Bool.toNat_true] at added
      rw [Bool.toNat_true, Nat.mul_one, Nat.mul_one]
      by_cases capped :
          p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ≤ step.partialWithdrawalCapacity
      · -- A block offering the whole cap adds one to the quotient and may lose `L - P` places.
        have more :
            pre.partialWithdrawalCapacity / p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat + 1 ≤
              (pre.partialWithdrawalCapacity + step.partialWithdrawalCapacity) /
                p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat := by
          rw [← Nat.add_div_right _ sweep]
          exact Nat.div_le_div_right (Nat.add_le_add_left capped _)
        have lost := Nat.mul_le_mul_left (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 -
          p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat) more
        rw [Nat.mul_add_one] at lost
        omega
      · -- Below the cap, the block offers every place the builders leave.
        omega

/-- A due entry is read once the full parents outweigh the builder queue, epochs and position.

The sweep cap `P` also costs up to `L - P` places for every `P` entries ahead.

Here `L` is one below the payload limit. -/
theorem pendingPartialWithdrawal_processed_of_fullParentCount
    -- The starting state comes from genesis deposits.
    {g : ForkedBeaconState p} (genesis : Genesis c K g)
    -- The history reaches the initial state, Gloas or later.
    (before : Run c K g { fork, state := first }) (gloas : .glamsterdam ≤ fork)
    -- The continuation stays in that fork.
    (run : Run c K { fork, state := first } { fork, state := last })
    -- The zero-based position and the entry.
    {i : ℕ} {w : PendingPartialWithdrawal}
    -- The initial queue holds this occurrence at that position.
    (queued : (first.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.toList[i]? =
      some w)
    -- The entry is already due.
    (due : w.withdrawableEpoch ≤ getCurrentEpoch first)
    -- The sweep reads at least one pending partial.
    (sweep : 0 < p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat)
    -- Allow for the opening builder queue, epoch payments and the cap of the sweep.
    (enough : (first.builderPendingWithdrawals gloas).data.size +
      p.SLOTS_PER_EPOCH.toNat * ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) +
      i + (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 -
          p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat) *
        (i / p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat) <
      (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2) * run.fullParentCount) :
    -- A block reads this occurrence and records its withdrawal if eligible or drops it otherwise.
    run.ProcessesPartialWithdrawal gloas i w := by
  apply pendingPartialWithdrawal_processed_of_capacity genesis before gloas run queued due
  -- A payload limit below two leaves no room on the right of the hypothesis.
  have payload : 2 ≤ p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
    refine Nat.le_of_not_lt fun small => ?_
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt small), Nat.zero_mul] at enough
    exact Nat.not_lt_zero _ enough
  have counted := run.mul_fullParentCount_add_builderBacklog_le gloas sweep payload
  -- A capacity of at most `i` would lose at most as many places to the cap as `i` does.
  refine Nat.lt_of_not_le fun small => ?_
  have := Nat.mul_le_mul_left
    (p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 - p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat)
    (Nat.div_le_div_right (c := p.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat) small)
  omega

end

end EthLib.Consensus
