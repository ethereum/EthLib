-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.DepositCarry
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ChainRoots
import Batteries.Data.UInt

/-!
# Proofs: epoch deadline for queued pending deposits

From Fulu, a finalized pending deposit is read in queue order by an epoch deadline.

The deadline follows from the per-epoch count and churn limits of the deposit pass ([EIP-7251]).

On mainnet it adds one epoch per 16 deposits ahead and one per 128 ETH up to and including it.

The Electra beacon chain specification sets both values, §Presets and §Configs.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus

/-- A run starting at `first` reads `entry` in a deposit pass by the end of `deadline`.

No deposit ahead of the entry at `first` has its fields, so the pass reads the entry at `place`. -/
def PendingDepositReadBy {preset : Preset} {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (electra : .pectra ≤ first.fork)
    (place : ℕ) (entry : PendingDeposit) (part : Run config checks first last)
    (deadline : ℕ) : Prop :=
  -- No deposit ahead of the entry at `first` has its fields, so the entry is the one at `place`.
  entry ∉ (first.state.pendingDeposits electra).data.toList.take place ∧
  -- A slot of the run, from a state at an epoch at most `deadline`, ends that epoch.
  ∃ (fork : Base.Fork) (state : BeaconState preset fork) (next : ForkedBeaconState preset)
    (ok : advanceSlotAcross config checks ⟨fork, state⟩ = .ok next)
    (run : AdvanceSlotRun config checks state),
    part.Contains (.slot ok) ∧ (getCurrentEpoch state).toNat ≤ deadline ∧
    run.next % preset.SLOTS_PER_EPOCH = 0 ∧
    -- Its epoch transition reaches the deposit stage at `before` and leaves it at `done`.
    ∃ (later : .pectra ≤ fork) (before done : BeaconState preset fork),
      EpochTrace (EpochStage.action config checks) (EpochStage.stagesBefore .pendingDeposits)
        run.cached before ∧
      processPendingDeposits config checks before later = .ok done ∧
      EpochTrace (EpochStage.action config checks) (EpochStage.stagesAfter .pendingDeposits)
        done run.epoched ∧
      -- The deposit stage computes these values, then runs `pass` over its whole queue.
      ∃ (nextEpoch : Epoch) (churn available : Gwei) (finalizedSlot : Slot) (pass : _),
        liftArith (Base.Uint64.addChecked (getCurrentEpoch before) 1) = .ok nextEpoch ∧
        depositChurnLimitAtFork config before = .ok churn ∧
        liftArith (Base.Uint64.addChecked (before.depositBalanceToConsume later) churn) =
          .ok available ∧
        liftArith (computeStartSlotAtEpoch preset before.finalizedCheckpoint.epoch) =
          .ok finalizedSlot ∧
        passPendingDeposits config checks (depositWaits before finalizedSlot) nextEpoch
          available before 0 0 #[] (before.pendingDeposits later).data.toList = .ok pass ∧
        -- The queue after holds the deposits the pass did not reach, then those it postponed.
        (done.pendingDeposits later).data = pass.1.rest.toArray ++ pass.1.postponed ∧
        -- The pass reads the prefix `read`, applies `applied` and postpones `postponed`.
        ∃ (ahead read applied postponed : List PendingDeposit),
          PassPendingDepositsFacts config checks (depositWaits before finalizedSlot) nextEpoch
            available before 0 0 #[] (before.pendingDeposits later).data.toList pass.1 read
            applied postponed ∧
          -- It reads the entry after `ahead`, which comes from the first `place` deposits.
          (ahead ++ [entry]).IsPrefix read ∧
          ahead.Sublist ((first.state.pendingDeposits electra).data.toList.take place) ∧
          -- No deposit ahead of the entry has its fields.
          entry ∉ ahead ∧
          -- It applies the entry, or postpones it: its validator exits and is not withdrawn.
          (entry ∈ applied ∨ entry ∈ postponed ∧
            depositTargetStatus before nextEpoch entry.pubkey = .ok (true, false))

namespace DepositDeadline

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus EpochStage

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {s t a b c : BeaconState preset fork}

/-- The pending deposit queue of a state from Electra, as a list. -/
private abbrev queue (e : .pectra ≤ fork) (s : BeaconState preset fork) : List PendingDeposit :=
  (s.pendingDeposits e).data.toList

/-- Deposits are only added at the end of the queue. -/
private def QueueGrows (s t : BeaconState preset fork) : Prop :=
  ∀ e : .pectra ≤ fork, queue e s <+: queue e t

private theorem QueueGrows.of_eq (h : t.pendingDeposits = s.pendingDeposits := by rfl) :
    QueueGrows s t :=
  fun e => by simp [queue, h]

private theorem QueueGrows.refl (s : BeaconState preset fork) : QueueGrows s s := .of_eq

private theorem QueueGrows.trans (x : QueueGrows a b) (y : QueueGrows b c) : QueueGrows a c :=
  fun e => (x e).trans (y e)

private theorem QueueGrows.push {e : .pectra ≤ fork} {d : PendingDeposit}
    (h : (t.pendingDeposits e).data = (s.pendingDeposits e).data.push d) : QueueGrows s t :=
  fun _ => ⟨[d], by simp [queue, h]⟩

private theorem QueueGrows.fold {α ε : Type} {f : BeaconState preset fork → α → Except ε _}
    (h : ∀ {a x b}, f a x = .ok b → QueueGrows a b) {l : List α} (ok : l.foldlM f s = .ok t) :
    QueueGrows s t :=
  foldlM_ok_rel QueueGrows QueueGrows.refl QueueGrows.trans (fun _ _ _ => h) ok

private theorem queueGrows_depositRequest {e : .pectra ≤ fork} {r : DepositRequest}
    (ok : processDepositRequest s e r = .ok t) : QueueGrows s t := by
  obtain ⟨_, rec⟩ := recordDepositRequestsStart_eq (state := s) (index := r.index)
  simp only [processDepositRequest, rec, liftAccessor_ok, addPendingDeposit, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨pending, appended, rfl⟩ := ok
  exact .push (appendWithinLimit_data appended)

private theorem queueGrows_withdrawalRequest {e : .pectra ≤ fork} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest config s e r = .ok t) : QueueGrows s t :=
  .of_eq (loadKept_processWithdrawalRequest ok).2

private theorem queueGrows_consolidationRequest {e : .pectra ≤ fork} {r : ConsolidationRequest}
    (ok : processConsolidationRequest config s e r = .ok t) : QueueGrows s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, sw⟩ | ⟨_, _, _, _, _, qd⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps sw
    have same : run.switched.pendingDeposits = s.pendingDeposits := by
      obtain ⟨_, w⟩ := setValidator_ok run.switchedOk
      rw [w]
      rfl
    obtain ⟨q, _⟩ := queueExcessActiveBalance_steps run.queuedOk
    have ⟨_, l, h, _⟩ := queueExcessActiveBalance_balance q.balanceOk run.queuedOk
    exact (QueueGrows.of_eq same).trans fun _ => ⟨l, h.symm⟩
  · exact .of_eq (loadKept_queueConsolidation qd).2

private theorem queueGrows_executionRequests {b : BeaconBlockBody preset fork}
    {e : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s b e = .ok t) : QueueGrows s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, a, _, w, c⟩ := ok
  exact (QueueGrows.fold queueGrows_depositRequest a).trans <|
    (QueueGrows.fold queueGrows_withdrawalRequest w).trans
      (QueueGrows.fold queueGrows_consolidationRequest c)

private theorem queueGrows_parentPayload {g : .glamsterdam ≤ fork}
    {b : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s g b = .ok t) : QueueGrows s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, u, _, _, _, _, x, _, _, _, o0, o1, o2, o3, o4, o5, -, -, fin⟩
  · exact .refl _
  have zero : QueueGrows s u := by
    rw [settleParentPayment_eq o0]
    exact .of_eq
  have four := QueueGrows.fold (fun ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; exact .of_eq) o4
  have five := QueueGrows.fold (fun ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok; exact .of_eq) o5
  exact zero.trans <| (QueueGrows.fold queueGrows_depositRequest o1).trans <|
    (QueueGrows.fold queueGrows_withdrawalRequest o2).trans <|
    (QueueGrows.fold queueGrows_consolidationRequest o3).trans <| four.trans <|
    five.trans (by rw [fin]; exact .of_eq)

private theorem queueGrows_deposit (e : .pectra ≤ fork) {before : fork < .heze} {d : Deposit}
    (ok : processDeposit config checks before s d = .ok t) : QueueGrows s t := by
  obtain ⟨_, _, n, _, ap⟩ := processDeposit_ok ok
  refine (QueueGrows.of_eq (t := { s with eth1DepositIndex := fun _ => n })).trans ?_
  rcases applyDeposit_cases ap with h | ⟨e, m, p, ad, pu, rfl⟩ | ⟨lt, _⟩
  · rw [h]
    exact .refl _
  · refine QueueGrows.trans (b := m) ?_ (.push (e := e) pu)
    rcases ad with rfl | ⟨_, ad⟩
    · exact .refl _
    · exact .of_eq (addValidatorToRegistry_pendingDeposits ad)
  · exact absurd e (Nat.not_le_of_lt lt)

/-- A block only adds deposits at the end of the queue. -/
private theorem queueGrows_block (e : .pectra ≤ fork) {engine : ExecutionEngine preset fork}
    {b : BeaconBlock preset fork} (ok : processBlock config checks engine s b = .ok t) :
    QueueGrows s t := by
  let laws : BlockOperationLaws config checks (QueueGrows (preset := preset) (fork := fork)) :=
    { refl := QueueGrows.refl
      trans := QueueGrows.trans
      proposerSlashing := fun h => .of_eq (loadKept_processProposerSlashing h).2
      attesterSlashing := fun h => .of_eq (loadKept_processAttesterSlashing h).2
      attestation := fun h => .of_eq (loadKept_processAttestation h).2
      deposit := queueGrows_deposit e
      initiateValidatorExit := fun h => .of_eq (loadKeptLaws.initiateValidatorExit h).2
      setValidatorAt := fun _ h _ _ => by
        obtain ⟨_, rfl⟩ := setValidatorAt_ok h
        exact .of_eq
      executionRequests := queueGrows_executionRequests }
  refine laws.processBlock (fun st => st.step_of QueueGrows QueueGrows.refl QueueGrows.trans
    (fun _ h => queueGrows_parentPayload h) (fun h => ?_)
    (fun _ h => .of_eq (loadKept_processBlockExecution h).2) (fun h => ?_) (fun _ h => ?_))
    (fun h => ?_) ok
  · obtain ⟨_, _, rfl⟩ := processBlockHeader_eq h
    exact .of_eq
  · obtain ⟨_, rfl⟩ := processRandao_eq h
    exact .of_eq
  · obtain ⟨_, _, r⟩ := processEth1Data_eq h
    rw [← r]
    exact .of_eq
  · obtain ⟨_, rfl⟩ := processSyncAggregate_eq h
    exact .of_eq

/-- The queue and the carry stay. -/
private abbrev QueueCarryKept (s t : BeaconState preset fork) : Prop :=
  t.pendingDeposits = s.pendingDeposits ∧ t.depositBalanceToConsume = s.depositBalanceToConsume

/-- A stage other than justification and the deposits keeps them. -/
private theorem queueCarryKept_stage {k : EpochStage} (a : k ≠ .justification)
    (b : k ≠ .pendingDeposits)
    (ok : action config checks k s = .ok t) : QueueCarryKept s t := by
  refine ⟨?_, (action_cases.mp ok).depositCarry b⟩
  by_cases p : k = .payments ∨ k = .participation
  · have edge := action_cases.mp ok
    rcases p with rfl | rfl <;> simp only [EpochStage.Edge] at edge <;> split at edge
    · exact (loadKept_builderPayments edge).2
    all_goals cases edge; rfl
  exact (loadKeptLaws.epochEdge ⟨a, p ∘ .inl, p ∘ .inr, b⟩ ok).2

private theorem queueCarryKept_stages {l : List EpochStage}
    (a : ∀ k ∈ l, k ≠ .justification ∧ k ≠ .pendingDeposits)
    (tr : EpochTrace (action config checks) l s t) : QueueCarryKept s t :=
  tr.transport QueueCarryKept (fun _ => ⟨rfl, rfl⟩) (fun x y => ⟨y.1.trans x.1, y.2.trans x.2⟩)
    fun k m _ _ ok => queueCarryKept_stage (a k m).1 (a k m).2 ok

/-- A slot keeps the queue and the carry, or it ends the epoch with one deposit pass. -/
private theorem advanceSlot_queue
    -- The state is at Electra or later.
    (e : .pectra ≤ fork)
    -- Advancing one slot succeeds.
    (ok : advanceSlot config checks s = .ok t)
    -- The pre-state satisfies the transition invariant.
    (inv : Invariant s) :
    -- Either the slot stays in the same epoch and keeps the queue and carry.
    QueueCarryKept s t ∧ getCurrentEpoch t = getCurrentEpoch s ∨
    -- Or it ends the epoch, which runs the epoch transition.
    ∃ (run : AdvanceSlotRun config checks s) (b a : BeaconState preset fork),
      run.next % preset.SLOTS_PER_EPOCH = 0 ∧
      -- The stages before the deposit pass reach `b`, the pass reaches `a`, then the rest.
      EpochTrace (action config checks) (stagesBefore .pendingDeposits) run.cached b ∧
      processPendingDeposits config checks b e = .ok a ∧
      EpochTrace (action config checks) (stagesAfter .pendingDeposits) a run.epoched ∧
      -- Before the pass, the queue, the carry and the slot are those of the start.
      QueueCarryKept s b ∧ b.slot = s.slot ∧
      -- The finalized epoch does not go back before the pass.
      s.finalizedCheckpoint.epoch ≤ b.finalizedCheckpoint.epoch ∧
      -- The stages after the pass keep the queue and the carry.
      QueueCarryKept a t ∧
      -- The epoch grows by one.
      (getCurrentEpoch t).toNat = (getCurrentEpoch s).toNat + 1 := by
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
    have tr := processEpoch_trace eO
    rw [epochStages_eq_cut .pendingDeposits] at tr
    obtain ⟨b, a, pre, dep, post⟩ := EpochTrace.cut.mp tr
    have dep := action_cases.mp dep
    simp only [EpochStage.Edge, e, ↓reduceDIte] at dep
    refine .inr ⟨run, b, a, z, pre, dep, post, ?_⟩
    have inv := (frame_processSlot run.cachedOk).invariant inv
    change EpochTrace _ (.justification :: [.inactivity, .rewards, .registry, .slashings,
      .eth1Reset]) _ _ at pre
    obtain _ | ⟨j, pre⟩ := pre
    have jc := (action_cases.mp j).depositCarry nofun
    have j := action_cases.mp j
    simp only [EpochStage.Edge] at j
    have ji := processJustificationAndFinalization_invariant inv.ordered inv.settled j
    have p := queueCarryKept_stages (by decide) pre
    have o : ∀ k ∈ [EpochStage.inactivity, .rewards, .registry, .slashings, .eth1Reset],
      k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧ k ≠ .pendingDeposits := by decide
    have w := pre.transport MutatorFrame (fun _ => mutatorEpochFrameLaws.refl _)
      mutatorEpochFrameLaws.trans fun k m _ _ ok => mutatorEpochFrameLaws.epochEdge (o k m) ok
    have h := And.intro (show QueueCarryKept run.cached b from
      ⟨p.1.trans (loadKept_justification j).2, p.2.trans jc⟩)
      (And.intro (w.slot.trans ji.2.2.2.1) (w.finalized ▸ ji.2.1))
    rw [eq] at h
    have q := queueCarryKept_stages (by decide) post
    exact ⟨h.1, h.2.1, h.2.2, q, ep⟩
  · rw [ite_eq_right z, Nat.add_zero] at ep
    exact .inl ⟨show QueueCarryKept s run.epoched by rw [eO, eq]; exact ⟨rfl, rfl⟩,
      UInt64.toNat_inj.mp ep⟩

/-- The deposit churn limit is at least any whole-increment floor within the caps. -/
private theorem churnFloor_le_depositChurnLimit {C : ℕ}
    (d : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣ C)
    (l : C ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat)
    (a : fork < .glamsterdam → C ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat)
    (g : .glamsterdam ≤ fork → C ≤ config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat)
    {c : Gwei} (ok : depositChurnLimitAtFork config s = .ok c) : C ≤ c.toNat := by
  have r : ∀ (x y : Gwei),
      roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA x) = .ok y →
      C ≤ y.toNat := by
    intro x y hok
    obtain ⟨_, rfl⟩ := roundToIncrement_ok_iff.mp hok
    rw [toNat_rounded (preset := preset), ← Nat.div_mul_self_eq_mod_sub_self]
    exact (Nat.div_mul_cancel d).ge.trans <| Nat.mul_le_mul_right _ <|
      Nat.div_le_div_right (by rw [UInt64.toNat_max]; omega)
  by_cases h : .glamsterdam ≤ fork
  · rw [depositChurnLimitAtFork_of_gloas h] at ok
    simp only [getActivationChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
      getExitChurnLimit_ok_iff] at ok
    obtain ⟨_, ⟨_, _, _, r1⟩, rfl⟩ := ok
    rw [UInt64.toNat_min]
    exact Nat.le_min.mpr ⟨g h, r _ _ r1⟩
  · have h := Nat.lt_of_not_le h
    rw [depositChurnLimitAtFork_of_lt h] at ok
    simp only [getActivationExitChurnLimit, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, getBalanceChurnLimit_ok_iff] at ok
    obtain ⟨_, ⟨_, _, _, r1⟩, rfl⟩ := ok
    rw [UInt64.toNat_min]
    exact Nat.le_min.mpr ⟨a h, r _ _ r1⟩

private theorem amount_sub {x y : List PendingDeposit} (h : x.Sublist y) :
    pendingAmount x ≤ pendingAmount y :=
  (h.map _).sum_le_sum fun _ _ => Nat.zero_le _

private theorem amount_tail (l : List PendingDeposit) : pendingAmount l.tail ≤ pendingAmount l :=
  amount_sub l.tail_sublist

private theorem amount_append (x y : List PendingDeposit) :
    pendingAmount (x ++ y) = pendingAmount x + pendingAmount y := by
  simp [pendingAmount]

/-- The deposit still waits after `e1` count-capped epochs and `e2` churn-capped epochs.

`M` is the count cap, `C` the churn floor, `E` the start epoch, `K` the carry, `n` the epoch. -/
private def StillQueued (f : Fork) (L : List PendingDeposit) (d : PendingDeposit)
    (M C E K n : ℕ) (x : ForkedBeaconState preset) : Prop :=
  f ≤ x.fork ∧ ∃ (e : .pectra ≤ x.fork) (l : _) (m : _) (e1 e2 : ℕ),
    -- The deposit waits behind `l`, which comes from the deposits `L` ahead of it at the start.
    queue e x.state = l ++ d :: m ∧ l.Sublist L ∧
    -- The epochs so far are `e1` count-capped ones, each reading `M` deposits ahead, and `e2`.
    n = E + e1 + e2 ∧ M * e1 + l.length ≤ L.length ∧
    -- With the carry `K`, the churn-capped epochs took at least `C` each of the amounts ahead.
    C * e2 + pendingAmount (l ++ [d]) ≤ pendingAmount (L ++ [d]) + K ∧
    -- Without the carry, the same holds once the first waiting deposit is left out.
    C * e2 + pendingAmount (l ++ [d]).tail ≤ pendingAmount (L ++ [d])

variable {f : Fork} {L : List PendingDeposit} {d : PendingDeposit} {M C E K n : ℕ}
  {x y : ForkedBeaconState preset}

/-- At a crossing into Gloas, the deposit has no builder credentials. -/
private abbrev NoBuilderCrossing (d : PendingDeposit) (f g : Fork) : Prop :=
  isBuilderWithdrawalCredential d.withdrawalCredentials = false ∨
    g < .glamsterdam ∨ .glamsterdam ≤ f

/-- From Fulu, an upgrade keeps the deposit waiting, with no new deposit ahead of it. -/
private theorem stillQueued_upgradeNext {z : {z : ForkedBeaconState preset // x.fork < z.fork}}
    (fu : .fusaka ≤ f) (ok : upgradeNext config checks x = .ok z)
    (nb : NoBuilderCrossing d f z.val.fork) (h : StillQueued f L d M C E K n x) :
    StillQueued f L d M C E K n z.val := by
  obtain ⟨le, e, l, m, e1, e2, q, sb, h1, h2, h3, h4⟩ := h
  have ez : .pectra ≤ z.val.fork := Nat.le_trans e (Nat.le_of_lt z.property)
  suffices ∃ l' m', queue ez z.val.state = l' ++ d :: m' ∧ l'.Sublist l by
    obtain ⟨l', m', q', sb'⟩ := this
    have two : (l' ++ [d]).Sublist (l ++ [d]) := sb'.append_right [d]
    have len := sb'.length_le
    have a := amount_sub two
    have b := amount_sub two.tail
    exact ⟨Nat.le_trans le (Nat.le_of_lt z.property), ez, l', m', e1, e2, q',
      sb'.trans sb, h1, by omega, by omega, by omega⟩
  obtain ⟨g, s⟩ := x
  have fu := Nat.le_trans fu le
  cases g <;> first
    | exact absurd fu (by dsimp only; decide)
    | cases ok
    | obtain ⟨u, uO, ⟨⟩⟩ := bind_ok_iff.mp ok
  -- The upgrade to Heze copies the queue.
  case glamsterdam.refl => exact ⟨l, m, q, .refl l⟩
  have pn := nb.resolve_right (by
    rintro (w | w)
    · exact absurd w (by dsimp only; decide)
    · exact absurd (Nat.le_trans w le) (by dsimp only; decide))
  simp only [upgradeToGloas, onboardBuildersFromPendingDeposits, bind_ok_iff,
    ← Array.foldlM_toList] at uO
  obtain ⟨_, -, _, -, ⟨v, k⟩, fo, ⟨⟩⟩ := uO
  change List.foldlM _ _ (queue e s) = _ at fo
  rw [q, List.foldlM_append] at fo
  obtain ⟨⟨v1, k1⟩, f1, fo⟩ := bind_ok_iff.mp fo
  rw [List.foldlM_cons, onboardDeposit_of_not_builder_credential pn] at fo
  obtain ⟨a, ha, sa⟩ := foldlM_onboardDeposit_sublist f1
  obtain ⟨b, hb, _⟩ := foldlM_onboardDeposit_sublist fo
  exact ⟨a, b, show k.toList = _ by simp [hb, ha], sa⟩

private theorem stillQueued_processUpgrades (fu : .fusaka ≤ f)
    (ok : processUpgrades config checks x = .ok y) (nb : NoBuilderCrossing d f y.fork)
    (h : StillQueued f L d M C E K n x) : StillQueued f L d M C E K n y := by
  fun_induction processUpgrades config checks x generalizing y with
  | case1 x _ more =>
    obtain ⟨z, zO, rest⟩ := bind_ok_iff.mp ok
    exact more z rest nb (stillQueued_upgradeNext fu zO
      (nb.imp_right (·.imp_left (Nat.lt_of_le_of_lt (processUpgrades_fork_le rest)))) h)
  | case2 x _ =>
    cases ok
    exact h

end DepositDeadline

/-- From Fulu, a run past the count and churn deadline reads a finalized pending deposit. -/
theorem Run.pendingDeposit_read_by_deadline
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {genesis first last : ForkedBeaconState preset} {place : ℕ} {entry : PendingDeposit}
    -- `genesis` is a genesis state.
    (gen : Genesis config checks genesis)
    -- The run reaches `first` from genesis.
    (reached : Run config checks genesis first)
    -- The run continues from `first` to `last`.
    (tail : Run config checks first last)
    -- The starting state is at Electra or later, which names its queue below.
    (electra : .pectra ≤ first.fork)
    -- The starting state is at Fulu or later.
    --
    -- Fulu drops the wait of deposit requests for the old deposit mechanism.
    --
    -- The Fulu beacon chain specification says so, §Modified `process_pending_deposits`.
    (fulu : .fusaka ≤ first.fork)
    -- The entry is in the pending deposit queue at `first`, with `place` entries ahead of it.
    (found : (first.state.pendingDeposits electra).data.toList[place]? = some entry)
    -- No deposit ahead of the entry at `first` has the same fields.
    (distinct : entry ∉ (first.state.pendingDeposits electra).data.toList.take place)
    -- The entry and those ahead of it have slots at most the first slot of the finalized epoch.
    (finalized : ∀ d ∈ (first.state.pendingDeposits electra).data.toList.take (place + 1),
      d.slot.toNat ≤ first.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- If the run crosses into Gloas, the entry does not carry builder credentials.
    --
    -- Such a deposit may leave the queue at the upgrade to Gloas instead.
    (nonBuilder : isBuilderWithdrawalCredential entry.withdrawalCredentials = false ∨
      last.fork < .glamsterdam ∨ .glamsterdam ≤ first.fork)
    -- A positive churn floor `churn`, in Gwei.
    (churn : ℕ) (churnPos : 0 < churn)
    -- The per-epoch cap on the number of pending deposits is positive.
    (countPos : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The churn floor is a multiple of the effective balance increment.
    (divisible : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣ churn)
    -- The churn floor is at most the minimum Electra churn limit.
    (leMin : churn ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat)
    -- If the run starts before Gloas, the churn floor fits the activation-exit churn cap.
    (leCapPre : first.fork < .glamsterdam →
      churn ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat)
    -- If the run reaches Gloas, the churn floor fits the activation churn cap.
    --
    -- That cap is 256 ETH on mainnet: Gloas beacon chain specification, §Configs, Validator cycle.
    (leCapGloas : .glamsterdam ≤ last.fork →
      churn ≤ config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat)
    -- The run reaches an epoch strictly past the count-and-churn deadline.
    (past : (getCurrentEpoch first.state).toNat +
      place / preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
      pendingAmount ((first.state.pendingDeposits electra).data.toList.take (place + 1)) / churn <
      (getCurrentEpoch last.state).toNat) :
    -- Some epoch transition in the tail reads the entry by the deadline.
    PendingDepositReadBy electra place entry tail
      ((getCurrentEpoch first.state).toNat +
        place / preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
        pendingAmount ((first.state.pendingDeposits electra).data.toList.take (place + 1)) /
          churn) := by
  open EthLib.Base EthLib.Base.Uint64 DepositDeadline in
  have hd : (queue electra first.state)[place]? = some entry := found
  have pl := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨L, hL⟩ : ∃ L, (queue electra first.state).take place = L := ⟨_, rfl⟩
  have len : L.length = place := by rw [← hL, List.length_take]; omega
  have tk : (queue electra first.state).take (place + 1) = L ++ [entry] := by
    rw [← hL, List.take_add_one, hd]
    rfl
  generalize hM : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = M at *
  set total := pendingAmount ((queue electra first.state).take (place + 1))
  set start := (getCurrentEpoch first.state).toNat
  set D := start + place / M + total / churn
  have tot : total = pendingAmount (L ++ [entry]) := by rw [← tk]
  have fresh : entry ∉ L := by rw [← hL]; exact distinct
  replace finalized : ∀ x ∈ (queue electra first.state).take (place + 1), _ := finalized
  rw [tk] at finalized
  have cap : ∀ {n e1 e2 j k}, n = start + e1 + e2 → M * e1 + j ≤ L.length →
      churn * e2 + k ≤ pendingAmount (L ++ [entry]) → n ≤ D := by
    intro n e1 e2 j k h1 h2 h4
    have x1 : e1 ≤ place / M := (Nat.le_div_iff_mul_le countPos).mpr (by rw [Nat.mul_comm]; omega)
    have x2 : e2 ≤ total / churn :=
      (Nat.le_div_iff_mul_le churnPos).mpr (by rw [Nat.mul_comm, tot]; omega)
    omega
  have walk : ∀ {z} (part : Run config checks first z), z.fork ≤ last.fork →
      PendingDepositReadBy electra place entry part D ∨
        ∃ e : .pectra ≤ z.fork, first.state.finalizedCheckpoint.epoch ≤
            z.state.finalizedCheckpoint.epoch ∧
          StillQueued first.fork L entry M churn start (z.state.depositBalanceToConsume e).toNat
            (getCurrentEpoch z.state).toNat z := by
    intro z part zl
    induction part with
    | nil =>
      refine .inr ⟨electra, UInt64.le_refl _, Nat.le_refl _, electra, L,
        (queue electra first.state).drop (place + 1), 0, 0, ?_, .refl _, by omega, by omega,
        by omega, by simpa using amount_tail (L ++ [entry])⟩
      have w := (List.take_append_drop (place + 1) (queue electra first.state)).symm
      rwa [tk, List.append_assoc] at w
    | @snoc y z pre st ih =>
      have yf := Nat.le_trans st.chainStep.fork_le zl
      rcases ih yf with ⟨d0, g, s, n, ok, r, mem, rest⟩ |
        ⟨ey, fz, fx, el, l, m, e1, e2, q, sb, h1, h2, h3, h4⟩
      · exact .inl ⟨d0, g, s, n, ok, r, .earlier mem _, rest⟩
      have im := (reached.append pre).invariant gen.invariant
      rcases st with ok | ⟨_, _, _, ok⟩
      swap
      · obtain ⟨bO, rfl⟩ := applySignedBlock_steps ok
        obtain ⟨a, ha⟩ := queueGrows_block el bO.processedOk el
        have eq := frame_processBlock bO.processedOk
        refine .inr ⟨el, eq.finalized ▸ fz, fx, el, l, m ++ a, e1, e2,
          by change queue el bO.processed = _; rw [← ha, q]; simp, sb, ?_, h2, ?_, h4⟩
        · rw [← h1, getCurrentEpoch, eq.slot]; rfl
        · rwa [depositCarry_processBlock bO.processedOk]
      obtain ⟨g, s⟩ := y
      obtain ⟨t, sO, uO⟩ := bind_ok_iff.mp ok
      have ff := processUpgrades_fork_le uO
      suffices PendingDepositReadBy electra place entry (pre.snoc (.slot ok)) D ∨
          StillQueued first.fork L entry M churn start (t.depositBalanceToConsume el).toNat
            (getCurrentEpoch t).toNat ⟨g, t⟩ by
        have ez := Nat.le_trans el ff
        refine this.imp_right fun w =>
          ⟨ez, UInt64.le_trans fz (advanceSlotAcross_invariant im ok).2, ?_⟩
        have cz : (z.state.depositBalanceToConsume ez).toNat = _ := (dite_eq_left ez).symm.trans
          ((depositCarry_processUpgrades uO).trans (dite_eq_left el))
        rw [cz, getCurrentEpoch, processUpgrades_slot uO]
        exact stillQueued_processUpgrades fulu uO
          (nonBuilder.imp_right (·.imp_left (Nat.lt_of_le_of_lt zl))) w
      rcases advanceSlot_queue el sO im with ⟨⟨sq, sc⟩, te⟩ |
        ⟨run, b, a, bd, t1, ok', t3, ⟨sq, sc⟩, bs, bf, ⟨tq, tc⟩, te⟩
      · rw [te, sc]
        exact .inr ⟨fx, el, l, m, e1, e2, by rw [queue, sq]; exact q, sb, h1, h2, h3, h4⟩
      have bQ : queue el b = queue el s := by rw [queue, sq]
      obtain ⟨n, v, av, fs, pass, nO, cO, avO, fsO, ps, -, -, qa, car⟩ :=
        processPendingDeposits_pass ok'
      obtain ⟨read, ap, mv, f⟩ := passPendingDeposits_applied ps
      have avv := (addChecked_ok_iff.mp (mapError_ok_iff.mp avO)).2
      have fsv := (computeStartSlotAtEpoch_ok_iff.mp (mapError_ok_iff.mp fsO)).2
      have sp : queue el b = _ := f.split
      have qa' : queue el a = pass.1.rest ++ mv := by rw [queue, qa]; simp [f.pushed]
      have rd : (l ++ [entry]).IsPrefix read ∨
          ∃ l', l = read ++ l' ∧ pass.1.rest = l' ++ entry :: m := by
        rcases List.append_eq_append_iff.mp ((bQ.trans q).symm.trans sp) with
          ⟨_ | ⟨x, w⟩, h1, h2⟩ | ⟨w, h1, h2⟩
        · exact .inr ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
        · cases h2
          exact .inl ⟨w, by simp [h1]⟩
        · exact .inr ⟨w, h1, h2⟩
      rcases rd with rd | ⟨l', rfl, hr⟩
      · refine .inl ⟨distinct, g, s, z, ok, run, .last pre _, cap h1 h2 h4, bd, el, b, a, t1,
          ok', t3, n, _, av, fs, pass, nO, cO, avO, fsO, ps, qa, l, read, ap, mv, f, rd,
          by rwa [hL], fun mem => fresh (sb.subset mem), ?_⟩
        refine (List.mem_append.mp (f.perm.symm.subset (rd.subset (by simp)))).imp_right fun y' =>
          ⟨y', ?_⟩
        rw [f.movedFilter, List.mem_filter] at y'
        revert y'
        cases depositTargetStatus b n entry.pubkey <;> simp [Except.toOption]
      obtain ⟨x, w, hx⟩ := List.exists_cons_of_ne_nil (l := l' ++ [entry]) (by simp)
      have goes : depositWaits b fs x = false := by
        have two : ((read ++ l') ++ [entry]).Sublist (L ++ [entry]) := sb.append_right [entry]
        have hx' : x ∈ L ++ [entry] := two.subset (by rw [List.append_assoc, hx]; simp)
        have le := (finalized x hx').trans (Nat.mul_le_mul_right _ (UInt64.le_trans fz bf))
        refine depositWaits_eq_false_iff.mpr ⟨UInt64.le_iff_toNat_le.mpr (fsv ▸ le), fun z' => ?_⟩
        rw [bridgeDepositsPending,
          dite_eq_right (fun w' => Nat.not_le_of_lt w'.2 (Nat.le_trans fulu fx))] at z'
        cases z'
      have tk' := f.used
      have := amount_sub (read.filter_sublist (p := fun deposit =>
        (depositTargetStatus b n deposit.pubkey).toOption == some (false, false)))
      rw [UInt64.toNat_zero] at tk'
      have qt : queue el t = l' ++ entry :: (m ++ mv) := by rw [queue, tq, ← queue, qa', hr]; simp
      have sb' := (List.sublist_append_right read l').trans sb
      have := churnFloor_le_depositChurnLimit divisible leMin
        (fun w' => leCapPre (Nat.lt_of_le_of_lt fx w'))
        (fun w' => leCapGloas (Nat.le_trans w' (Nat.le_trans ff zl))) cO
      have := amount_tail (l' ++ [entry])
      rw [← sc, List.append_assoc, amount_append] at h3
      rw [List.length_append] at h2
      rw [te, h1, tc, car]
      refine .inr ⟨fx, el, l', m ++ mv, ?_⟩
      rcases f.stops x (w ++ m) (by rw [hr, ← List.cons_append, ← hx]; simp) with
        z' | z' | ⟨-, z', re⟩
      · rw [goes] at z'
        cases z'
      · refine ⟨e1 + 1, e2, qt, sb', by omega, by rw [Nat.mul_succ]; omega, ?_, ?_⟩
        all_goals
          obtain ⟨x', rd', rfl⟩ := List.exists_cons_of_length_pos (l := read) (by omega)
          simp only [List.cons_append, List.tail_cons, List.append_assoc] at h4
          rw [amount_append] at h4
          omega
      · have := UInt64.le_iff_toNat_le.mp (passPendingDeposits_processed_le ps UInt64.zero_le)
        have hc : pendingAmount (l' ++ [entry]) =
            x.amount.toNat + pendingAmount (l' ++ [entry]).tail := by
          simp [hx, pendingAmount]
        rw [ite_eq_left re]
        exact ⟨e1, e2 + 1, qt, sb', by omega, by omega, by rw [Nat.mul_succ]; omega,
          by rw [Nat.mul_succ]; omega⟩
  rcases walk tail (Nat.le_refl _) with w | ⟨_, -, -, -, l, m, e1, e2, -, -, h1, h2, -, h4⟩
  · exact w
  · exact absurd (cap h1 h2 h4) (Nat.not_le_of_lt past)

end EthLib.Consensus
