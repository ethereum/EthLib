-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.DepositCarry
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ChainRoots
import Batteries.Data.UInt

/-!
# Proofs: epoch deadline for queued pending deposits

From Fulu, a finalized pending deposit is read in queue order by a deadline set by [EIP-7251].

On mainnet, that deadline is one epoch per 16 entries ahead plus one epoch per 128 ETH.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus

/-- A run starting at `first` reads `entry` in a deposit pass by the end of `deadline`. -/
def PendingDepositReadBy {preset : Preset} {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (electra : .pectra ≤ first.fork)
    (place : ℕ) (entry : PendingDeposit) (part : Run config checks first last)
    (deadline : ℕ) : Prop :=
  ∃ (fork : Base.Fork) (state : BeaconState preset fork) (next : ForkedBeaconState preset)
    (ok : advanceSlotAcross config checks ⟨fork, state⟩ = .ok next)
    (run : AdvanceSlotRun config checks state),
    part.Contains (.slot ok) ∧ (getCurrentEpoch state).toNat ≤ deadline ∧
    ∃ (later : .pectra ≤ fork) (before done : BeaconState preset fork),
      EpochTrace (EpochStage.action config checks) (EpochStage.stagesBefore .pendingDeposits)
        run.cached before ∧
      processPendingDeposits config checks before later = .ok done ∧
      EpochTrace (EpochStage.action config checks) (EpochStage.stagesAfter .pendingDeposits)
        done run.epoched ∧
      ∃ (ahead read applied postponed rest : List PendingDeposit)
        (credited : BeaconState preset fork) (nextEpoch : Epoch),
        (state.pendingDeposits later).data.toList = read ++ rest ∧
        (ahead ++ [entry]).IsPrefix read ∧
        ahead.Sublist ((first.state.pendingDeposits electra).data.toList.take place) ∧
        (applied ++ postponed).Perm read ∧
        (done.pendingDeposits later).data.toList = rest ++ postponed ∧
        applied.foldlM (applyPendingDeposit config checks) before = .ok credited ∧
        done.validators = credited.validators ∧ done.balances = credited.balances ∧
        nextEpoch.toNat = (getCurrentEpoch state).toNat + 1 ∧
        (entry ∈ applied ∨ entry ∈ postponed ∧
          depositTargetStatus before nextEpoch entry.pubkey = .ok (true, false))

namespace DepositDeadline

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus EpochStage
open EthLib.Consensus renaming PendingDeposit → PD, BeaconState → BS, pendingAmount → amt

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {s t a b c : BS preset fork}

private theorem no {p q : Prop} (h : p) (d : ¬p := by dsimp only; decide) : q := absurd h d

private abbrev Q (e : .pectra ≤ fork) (s : BS preset fork) : List PD :=
  (s.pendingDeposits e).data.toList

/-- Deposits are only added at the end of the queue. -/
private def Grows (s t : BS preset fork) : Prop := ∀ e : .pectra ≤ fork, ∃ a, Q e t = Q e s ++ a

private theorem Grows.of_eq (h : t.pendingDeposits = s.pendingDeposits := by rfl) : Grows s t :=
  fun e => ⟨[], by simp [Q, h]⟩

private theorem Grows.refl (s : BS preset fork) : Grows s s := .of_eq

private theorem Grows.trans (x : Grows a b) (y : Grows b c) : Grows a c := fun e => by
  obtain ⟨l, h⟩ := x e
  obtain ⟨m, k⟩ := y e
  exact ⟨l ++ m, by rw [k, h, List.append_assoc]⟩

private theorem Grows.push {e : .pectra ≤ fork} {d : PD}
    (h : (t.pendingDeposits e).data = (s.pendingDeposits e).data.push d) : Grows s t :=
  fun _ => ⟨[d], by simp [Q, h]⟩

private theorem Grows.fold {α ε : Type} {f : BS preset fork → α → Except ε _}
    (h : ∀ {a x b}, f a x = .ok b → Grows a b) {l : List α} (ok : l.foldlM f s = .ok t) :
    Grows s t := foldlM_ok_rel Grows Grows.refl Grows.trans (fun _ _ _ => h) ok

private theorem request {e : .pectra ≤ fork} {r : DepositRequest}
    (ok : processDepositRequest s e r = .ok t) : Grows s t :=
  by
    obtain ⟨_, rec⟩ := recordDepositRequestsStart_eq (state := s) (index := r.index)
    simp only [processDepositRequest, rec, liftAccessor_ok, addPendingDeposit, bind_ok_iff,
      pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨pending, appended, rfl⟩ := ok
    exact .push (appendWithinLimit_data appended)

private theorem withdrawal {e : .pectra ≤ fork} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest config s e r = .ok t) : Grows s t :=
  .of_eq (loadKept_processWithdrawalRequest ok).2

private theorem consolidation {e : .pectra ≤ fork} {r : ConsolidationRequest}
    (ok : processConsolidationRequest config s e r = .ok t) : Grows s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, sw⟩ | ⟨_, _, _, _, _, qd⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps sw
    have same : run.switched.pendingDeposits = s.pendingDeposits := by
      obtain ⟨_, w⟩ := setValidator_ok run.switchedOk
      rw [w]
      rfl
    obtain ⟨q, _⟩ := queueExcessActiveBalance_steps run.queuedOk
    have ⟨_, l, h, _⟩ := queueExcessActiveBalance_balance q.balanceOk run.queuedOk
    exact (Grows.of_eq same).trans fun _ => ⟨l, h⟩
  · exact .of_eq (loadKept_queueConsolidation qd).2

private theorem requests {b : BeaconBlockBody preset fork}
    {e : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s b e = .ok t) : Grows s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, a, _, w, c⟩ := ok
  exact (Grows.fold request a).trans <| (Grows.fold withdrawal w).trans
      (Grows.fold consolidation c)

private theorem parent {g : .glamsterdam ≤ fork} {b : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s g b = .ok t) : Grows s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, u, _, _, _, _, x, _, o0, o1, o2, o3, o4, o5, -, fin⟩
  · exact .refl _
  have zero : Grows s u := by
    rw [settleParentPayment_eq o0]
    exact .of_eq
  have four := Grows.fold (fun ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; exact .of_eq) o4
  have five := Grows.fold (fun ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok; exact .of_eq) o5
  exact zero.trans <| (Grows.fold request o1).trans <| (Grows.fold withdrawal o2).trans <|
    (Grows.fold consolidation o3).trans <| four.trans <| five.trans (by rw [fin]; exact .of_eq)

private theorem deposit (e : .pectra ≤ fork) {d : Deposit}
    (ok : processDeposit config checks s d = .ok t) : Grows s t := by
  obtain ⟨_, _, n, _, ap⟩ := processDeposit_ok ok
  refine (Grows.of_eq (t := { s with eth1DepositIndex := n })).trans ?_
  rcases applyDeposit_cases ap with h | ⟨e, m, p, ad, pu, rfl⟩ | ⟨lt, _⟩
  · rw [h]
    exact .refl _
  · refine Grows.trans (b := m) ?_ (.push (e := e) pu)
    rcases ad with rfl | ⟨_, ad⟩
    · exact .refl _
    · exact .of_eq (addValidatorToRegistry_pendingDeposits ad)
  · exact absurd e (Nat.not_le_of_lt lt)

/-- A block only adds deposits at the end of the queue. -/
private theorem block (e : .pectra ≤ fork) {engine : ExecutionEngine preset fork}
    {b : BeaconBlock preset fork} (ok : processBlock config checks engine s b = .ok t) :
    Grows s t := by
  let laws : BlockOperationLaws config checks (Grows (preset := preset) (fork := fork)) :=
    { refl := Grows.refl
      trans := Grows.trans
      proposerSlashing := fun h => .of_eq (loadKept_processProposerSlashing h).2
      attesterSlashing := fun h => .of_eq (loadKept_processAttesterSlashing h).2
      attestation := fun h => .of_eq (loadKept_processAttestation h).2
      deposit := deposit e
      initiateValidatorExit := fun h => .of_eq (loadKeptLaws.initiateValidatorExit h).2
      setValidatorAt := fun _ h _ _ => by
        obtain ⟨_, rfl⟩ := setValidatorAt_ok h
        exact .of_eq
      executionRequests := requests }
  refine laws.processBlock (fun st => st.step_of Grows Grows.refl Grows.trans
    (fun _ h => parent h) (fun h => ?_)
    (fun _ h => .of_eq (loadKept_processBlockExecution h).2) (fun h => ?_) (fun h => ?_))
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

/-- A pass takes no more churn than the deposits that it reads. -/
private theorem taken {stop : PD → Bool} {n : Epoch} {av : Gwei} :
    ∀ {l : List PD} {s : BS preset fork} {p : Gwei} {c : ℕ} {w : Array PD} {r},
      passPendingDeposits config checks stop n av s p c w l = .ok r →
      r.1.processed.toNat + amt r.1.rest ≤ p.toNat + amt l := by
  intro l
  induction l <;> intro s p c w r ok <;> rw [passPendingDeposits] at ok
  · cases ok; exact le_rfl
  rename_i d l ih
  have am : amt (d :: l) = d.amount.toNat + amt l := by simp [pendingAmount]
  split at ok
  · cases ok; exact le_rfl
  obtain ⟨⟨x, y⟩, _, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, q, qO, ⟨⟩⟩ := by simpa only [bind_ok_iff] using ok
    have := ih qO; dsimp only; omega
  split at ok
  · obtain ⟨q, qO, ⟨⟩⟩ := bind_ok_iff.mp ok
    have := ih qO; dsimp only; omega
  simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at ok
  obtain ⟨tot, tO, ok⟩ := ok
  have tv := (addChecked_ok_iff.mp tO).2
  split at ok
  · cases ok; exact le_rfl
  obtain ⟨_, _, q, qO, ⟨⟩⟩ := by simpa only [bind_ok_iff] using ok
  have := ih qO
  dsimp only
  omega

/-- The queue and the carry stay. -/
private abbrev Same (s t : BS preset fork) : Prop := t.pendingDeposits = s.pendingDeposits ∧
  t.depositBalanceToConsume = s.depositBalanceToConsume

/-- A stage other than justification and the deposits keeps them. -/
private theorem stage {k : EpochStage} (a : k ≠ .justification) (b : k ≠ .pendingDeposits)
    (ok : action config checks k s = .ok t) : Same s t := by
  refine ⟨?_, (action_cases.mp ok).depositCarry b⟩
  by_cases p : k = .payments ∨ k = .participation
  · have edge := action_cases.mp ok
    rcases p with rfl | rfl <;> simp only [EpochStage.Edge] at edge <;> split at edge
    · exact (loadKept_builderPayments edge).2
    all_goals cases edge; rfl
  exact (loadKeptLaws.epochEdge ⟨a, p ∘ .inl, p ∘ .inr, b⟩ ok).2

private theorem stages {l : List EpochStage}
    (a : ∀ k ∈ l, k ≠ .justification ∧ k ≠ .pendingDeposits)
    (tr : EpochTrace (action config checks) l s t) : Same s t :=
  tr.transport Same (fun _ => ⟨rfl, rfl⟩) (fun x y => ⟨y.1.trans x.1, y.2.trans x.2⟩)
    fun k m _ _ ok => stage (a k m).1 (a k m).2 ok

/-- A slot inside an epoch keeps the queue, the carry and the epoch.

One that ends an epoch runs one deposit step, from `b` to `a`. -/
private theorem slot
    -- The state is at Electra or later.
    (e : .pectra ≤ fork)
    -- Advancing one slot succeeds.
    (ok : advanceSlot config checks s = .ok t)
    -- The pre-state satisfies the transition invariant.
    (inv : Invariant s) :
    -- Either the slot stays in the same epoch and keeps the queue and carry.
    Same s t ∧ getCurrentEpoch t = getCurrentEpoch s ∨
    -- Or it runs the epoch transition with one pending-deposits pass.
    ∃ (run : AdvanceSlotRun config checks s) (b a : BS preset fork),
      EpochTrace (action config checks) (stagesBefore .pendingDeposits) run.cached b ∧
      processPendingDeposits config checks b e = .ok a ∧
      EpochTrace (action config checks) (stagesAfter .pendingDeposits) a run.epoched ∧
      Same s b ∧ b.slot = s.slot ∧
      s.finalizedCheckpoint.epoch ≤ b.finalizedCheckpoint.epoch ∧ Same a t ∧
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
    refine .inr ⟨run, b, a, pre, dep, post, ?_⟩
    have inv := (frame_processSlot run.cachedOk).invariant inv
    change EpochTrace _ (.justification :: [.inactivity, .rewards, .registry, .slashings,
      .eth1Reset]) _ _ at pre
    obtain _ | ⟨j, pre⟩ := pre
    have jc := (action_cases.mp j).depositCarry nofun
    have j := action_cases.mp j
    simp only [EpochStage.Edge] at j
    have ji := processJustificationAndFinalization_invariant inv.ordered inv.settled j
    have p := stages (by decide) pre
    have o : ∀ k ∈ [EpochStage.inactivity, .rewards, .registry, .slashings, .eth1Reset],
      k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧ k ≠ .pendingDeposits := by decide
    have w := pre.transport MutatorFrame (fun _ => mutatorEpochFrameLaws.refl _)
      mutatorEpochFrameLaws.trans fun k m _ _ ok => mutatorEpochFrameLaws.epochEdge (o k m) ok
    have h := And.intro (show Same run.cached b from
      ⟨p.1.trans (loadKept_justification j).2, p.2.trans jc⟩)
      (And.intro (w.slot.trans ji.2.2.2.1) (w.finalized ▸ ji.2.1))
    rw [eq] at h
    have q := stages (by decide) post
    exact ⟨h.1, h.2.1, h.2.2, q, ep⟩
  · rw [ite_eq_right z, Nat.add_zero] at ep
    exact .inl ⟨show Same s run.epoched by rw [eO, eq]; exact ⟨rfl, rfl⟩, UInt64.toNat_inj.mp ep⟩

/-- The least churn of deposits, whatever the active stake. -/
private theorem floor {C : ℕ} (d : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣ C)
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

/-- What an upgrade keeps of a deposit: all but its key. -/
private abbrev dat (d : PD) := (d.withdrawalCredentials, d.amount, d.signature, d.slot)

private theorem amount_sub {x y : List PD} (h : (x.map dat).Sublist (y.map dat)) :
    amt x ≤ amt y := by
  have e : ∀ l : List PD, amt l = ((l.map dat).map (·.2.1.toNat)).sum := by
    simp [pendingAmount, Function.comp_def]
  rw [e, e]
  exact (h.map _).sum_le_sum fun _ _ => Nat.zero_le _

private theorem amount_tail (l : List PD) : amt l.tail ≤ amt l :=
  amount_sub (l.tail_sublist.map dat)

private theorem amount_append (x y : List PD) : amt (x ++ y) = amt x + amt y := by
  simp [pendingAmount]

/-- The deposit still waits after `e1` count-capped epochs and `e2` churn-capped epochs. -/
private def Prog (f : Fork) (L : List PD) (d : PD) (M C E K n : ℕ)
    (x : ForkedBeaconState preset) : Prop :=
  f ≤ x.fork ∧ ∃ (e : .pectra ≤ x.fork) (l : _) (m : _) (e1 e2 : ℕ),
    Q e x.state = l ++ d :: m ∧ l.Sublist L ∧
    n = E + e1 + e2 ∧ M * e1 + l.length ≤ L.length ∧ C * e2 + amt (l ++ [d]) ≤ amt (L ++ [d]) + K ∧
    C * e2 + amt (l ++ [d]).tail ≤ amt (L ++ [d])

variable {f : Fork} {L : List PD} {d : PD} {M C E K n : ℕ}
  {x y : ForkedBeaconState preset}

/-- The onboarding of builders keeps a sublist, in order. -/
private theorem onboard {ks} {l : List PD} :
    ∀ {s t : BeaconState preset .glamsterdam} {k k' : Array PD},
    l.foldlM (onboardDeposit config checks ks) (s, k) = .ok (t, k') →
    ∃ a, k'.toList = k.toList ++ a ∧ a.Sublist l := by
  induction l with
  | nil =>
    intro s t k k' ok
    cases ok
    exact ⟨[], by simp, .slnil⟩
  | cons d l ih =>
    intro s t k k' ok
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨u, v⟩, one, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨a, h, sb⟩ := ih rest
    rcases onboardDeposit_cases one with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · exact ⟨d :: a, by simp [h], sb.cons_cons d⟩
    all_goals exact ⟨a, h, sb.cons d⟩

/-- At a crossing into Gloas, the deposit has no builder credentials. -/
private abbrev NB (d : PD) (f g : Fork) : Prop :=
  isBuilderWithdrawalCredential d.withdrawalCredentials = false ∨
    g < .glamsterdam ∨ .glamsterdam ≤ f

/-- An upgrade from Fulu on keeps the deposit waiting, in its order. -/
private theorem upgrade {z : {z : ForkedBeaconState preset // x.fork < z.fork}}
    (fu : .fusaka ≤ f) (ok : upgradeNext config checks x = .ok z)
    (nb : NB d f z.val.fork) (h : Prog f L d M C E K n x) : Prog f L d M C E K n z.val := by
  obtain ⟨le, e, l, m, e1, e2, q, sb, h1, h2, h3, h4⟩ := h
  have ez : .pectra ≤ z.val.fork := Nat.le_trans e (Nat.le_of_lt z.property)
  suffices ∃ l' m', Q ez z.val.state = l' ++ d :: m' ∧ l'.Sublist l by
    obtain ⟨l', m', q', sb'⟩ := this
    have two : ((l' ++ [d]).map dat).Sublist ((l ++ [d]).map dat) :=
      (sb'.append_right [d]).map dat
    have len := sb'.length_le
    have a := amount_sub two
    have b := two.tail
    rw [← List.map_tail, ← List.map_tail] at b
    replace b := amount_sub b
    exact ⟨Nat.le_trans le (Nat.le_of_lt z.property), ez, l', m', e1, e2, q',
      sb'.trans sb, h1, by omega, by omega, by omega⟩
  obtain ⟨g, s⟩ := x
  have fu := Nat.le_trans fu le
  cases g <;> first
    | exact no fu
    | cases ok
    | obtain ⟨u, uO, ⟨⟩⟩ := bind_ok_iff.mp ok
  have pn := nb.resolve_right (by
    rintro (w | w)
    · exact no w
    · exact no (Nat.le_trans w le))
  simp only [upgradeToGloas, onboardBuildersFromPendingDeposits, bind_ok_iff,
    ← Array.foldlM_toList] at uO
  obtain ⟨_, -, _, -, ⟨v, k⟩, fo, ⟨⟩⟩ := uO
  change List.foldlM _ _ (Q e s) = _ at fo
  rw [q, List.foldlM_append] at fo
  obtain ⟨⟨v1, k1⟩, f1, fo⟩ := bind_ok_iff.mp fo
  rw [List.foldlM_cons, onboardDeposit_of_not_builder_credential pn] at fo
  obtain ⟨a, ha, sa⟩ := onboard f1
  obtain ⟨b, hb, _⟩ := onboard fo
  exact ⟨a, b, show k.toList = _ by simp [hb, ha], sa⟩

private theorem upgrades (fu : .fusaka ≤ f) (ok : processUpgrades config checks x = .ok y)
    (nb : NB d f y.fork) (h : Prog f L d M C E K n x) : Prog f L d M C E K n y := by
  fun_induction processUpgrades config checks x generalizing y with
  | case1 x _ more =>
    obtain ⟨z, zO, rest⟩ := bind_ok_iff.mp ok
    exact more z rest nb (upgrade fu zO
      (nb.imp_right (·.imp_left (Nat.lt_of_le_of_lt (processUpgrades_fork_le rest)))) h)
  | case2 x _ =>
    cases ok
    exact h

end DepositDeadline

/-- From Fulu, a finalized pending deposit is read by its count and churn deadline. -/
theorem Run.pendingDeposit_read_by_deadline
    {preset : Preset} {config : Config} {checks : SignatureChecks}
    {genesis first last : ForkedBeaconState preset} {place : ℕ} {entry : PendingDeposit}
    -- The run starts from genesis.
    (gen : Genesis config checks genesis)
    -- The run reaches `first` from genesis.
    (run0 : Run config checks genesis first)
    -- The run continues from `first` to `last`.
    (tail : Run config checks first last)
    -- The starting state is at Electra or later.
    (electra : .pectra ≤ first.fork)
    -- The starting state is at Fulu or later.
    (fulu : .fusaka ≤ first.fork)
    -- The entry stands at `place` in the pending deposit queue at `first`.
    (found : (first.state.pendingDeposits electra).data.toList[place]? = some entry)
    -- The entry and all entries ahead of it have slots at or before the finalized epoch start.
    (finalized : ∀ d ∈ (first.state.pendingDeposits electra).data.toList.take (place + 1),
      d.slot.toNat ≤ first.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- If the run crosses into Gloas, the entry does not carry builder credentials.
    (nonBuilder : isBuilderWithdrawalCredential entry.withdrawalCredentials = false ∨
      last.fork < .glamsterdam ∨ .glamsterdam ≤ first.fork)
    -- A positive churn floor in whole increments within the per-fork churn caps.
    (churn : ℕ) (churnPos : 0 < churn)
    -- At least one pending deposit is processed per epoch.
    (countPos : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The churn floor is a multiple of the effective balance increment.
    (divisible : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣ churn)
    -- The churn floor is at most the minimum Electra churn limit.
    (leMin : churn ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat)
    -- Before Gloas, the churn floor fits the activation-exit churn cap.
    (leCapPre : first.fork < .glamsterdam →
      churn ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat)
    -- From Gloas, the churn floor fits the activation churn cap.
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
  have hd : (Q electra first.state)[place]? = some entry := found
  have pl := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨L, hL⟩ : ∃ L, (Q electra first.state).take place = L := ⟨_, rfl⟩
  have len : L.length = place := by rw [← hL, List.length_take]; omega
  have tk : (Q electra first.state).take (place + 1) = L ++ [entry] := by
    rw [← hL, List.take_add_one, hd]
    rfl
  generalize hM : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = M at *
  set total := pendingAmount ((Q electra first.state).take (place + 1))
  set start := (getCurrentEpoch first.state).toNat
  set D := start + place / M + total / churn
  have tot : total = pendingAmount (L ++ [entry]) := by rw [← tk]
  replace finalized : ∀ x ∈ (Q electra first.state).take (place + 1), _ := finalized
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
          Prog first.fork L entry M churn start (z.state.depositBalanceToConsume e).toNat
            (getCurrentEpoch z.state).toNat z := by
    intro z part zl
    induction part with
    | nil =>
      refine .inr ⟨electra, UInt64.le_refl _, Nat.le_refl _, electra, L,
        (Q electra first.state).drop (place + 1), 0, 0, ?_, .refl _, by omega, by omega,
        by omega, by simpa using amount_tail (L ++ [entry])⟩
      have w := (List.take_append_drop (place + 1) (Q electra first.state)).symm
      rwa [tk, List.append_assoc] at w
    | @snoc y z pre st ih =>
      have yf := Nat.le_trans st.chainStep.fork_le zl
      rcases ih yf with ⟨g, s, n, ok, r, mem, rest⟩ |
        ⟨ey, fz, fx, el, l, m, e1, e2, q, sb, h1, h2, h3, h4⟩
      · exact .inl ⟨g, s, n, ok, r, .earlier mem _, rest⟩
      have im := (run0.append pre).invariant gen.invariant
      rcases st with ok | ⟨_, _, _, ok⟩
      swap
      · obtain ⟨bO, rfl⟩ := applySignedBlock_steps ok
        obtain ⟨a, ha⟩ := block el bO.processedOk el
        have eq := frame_processBlock bO.processedOk
        refine .inr ⟨el, eq.finalized ▸ fz, fx, el, l, m ++ a, e1, e2,
          by change Q el bO.processed = _; rw [ha, q]; simp, sb, ?_, h2, ?_, h4⟩
        · rw [← h1, getCurrentEpoch, eq.slot]; rfl
        · rwa [depositCarry_processBlock bO.processedOk]
      obtain ⟨g, s⟩ := y
      obtain ⟨t, sO, uO⟩ := bind_ok_iff.mp ok
      have ff := processUpgrades_fork_le uO
      suffices PendingDepositReadBy electra place entry (pre.snoc (.slot ok)) D ∨
          Prog first.fork L entry M churn start (t.depositBalanceToConsume el).toNat
            (getCurrentEpoch t).toNat ⟨g, t⟩ by
        have ez := Nat.le_trans el ff
        refine this.imp_right fun w =>
          ⟨ez, UInt64.le_trans fz (advanceSlotAcross_invariant im ok).2, ?_⟩
        have cz : (z.state.depositBalanceToConsume ez).toNat = _ := (dite_eq_left ez).symm.trans
          ((depositCarry_processUpgrades uO).trans (dite_eq_left el))
        rw [cz, getCurrentEpoch, processUpgrades_slot uO]
        exact upgrades fulu uO (nonBuilder.imp_right (·.imp_left (Nat.lt_of_le_of_lt zl))) w
      rcases slot el sO im with ⟨⟨sq, sc⟩, te⟩ |
        ⟨run, b, a, t1, ok', t3, ⟨sq, sc⟩, bs, bf, ⟨tq, tc⟩, te⟩
      · rw [te, sc]
        exact .inr ⟨fx, el, l, m, e1, e2, by rw [Q, sq]; exact q, sb, h1, h2, h3, h4⟩
      have be : getCurrentEpoch b = getCurrentEpoch s := by rw [getCurrentEpoch, bs]; rfl
      have bQ : Q el b = Q el s := by rw [Q, sq]
      obtain ⟨n, v, av, fs, pass, nO, cO, avO, fsO, ps, vals, bals, qa, car⟩ :=
        processPendingDeposits_pass ok'
      obtain ⟨read, ap, mv, f⟩ := passPendingDeposits_applied ps
      have nv := (addChecked_ok_iff.mp (mapError_ok_iff.mp nO)).2
      have avv := (addChecked_ok_iff.mp (mapError_ok_iff.mp avO)).2
      have fsv := (computeStartSlotAtEpoch_ok_iff.mp (mapError_ok_iff.mp fsO)).2
      have sp : Q el b = _ := f.split
      have qa' : Q el a = pass.1.rest ++ mv := by rw [Q, qa]; simp [f.pushed]
      have rd : (l ++ [entry]).IsPrefix read ∨
          ∃ l', l = read ++ l' ∧ pass.1.rest = l' ++ entry :: m := by
        rcases List.append_eq_append_iff.mp ((bQ.trans q).symm.trans sp) with
          ⟨_ | ⟨x, w⟩, h1, h2⟩ | ⟨w, h1, h2⟩
        · exact .inr ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
        · cases h2
          exact .inl ⟨w, by simp [h1]⟩
        · exact .inr ⟨w, h1, h2⟩
      rcases rd with rd | ⟨l', rfl, hr⟩
      · refine .inl ⟨g, s, z, ok, run, .last pre _, cap h1 h2 h4, el, b, a, t1, ok', t3,
          l, read, ap, mv, _, _, n, bQ.symm.trans sp, rd, ?_, f.perm, qa', f.applies,
          vals, bals, by simpa [be] using nv, ?_⟩
        · rwa [hL]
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
      have tk' := taken ps
      change _ ≤ _ + pendingAmount (Q el b) at tk'
      rw [sp, amount_append, UInt64.toNat_zero] at tk'
      have qt : Q el t = l' ++ entry :: (m ++ mv) := by rw [Q, tq, ← Q, qa', hr]; simp
      have sb' := (List.sublist_append_right read l').trans sb
      have := floor divisible leMin (fun w' => leCapPre (Nat.lt_of_le_of_lt fx w'))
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
