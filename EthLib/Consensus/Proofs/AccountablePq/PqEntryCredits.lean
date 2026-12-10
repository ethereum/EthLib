module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntrySlashed
public import EthLib.Consensus.Proofs.AccountablePq.PqEntrySources
-- The proof uses the private budgets without PQ and the losses of the charged positions.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
-- The proof uses the private migration facts of the upgrade to PQ.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade
-- The proof uses the private frames of the pending consolidations.
import all EthLib.Consensus.Proofs.Transition.PendingConsolidations
-- The proof uses the private replay of the branch, which ends with a reserve cut.
import all EthLib.Consensus.Proofs.DirectSafety.Apriori.SlotReplay

/-!
# The consolidation credits at the PQ entry state

A credit due at the PQ entry state is at most the effective balance of its source there.

There are at most the limit of pending consolidations, so the credits are at most that many caps.

The PQ upgrade can move the withdrawable epoch of an unregistered source into the window.

When each consolidation backlog fits the delay of unregistered validators, it moves none.

Then each source due at the PQ entry state was due at `x`, or a request of the branch queued it.

The gain budget funds a source due at `x`, through the payments that follow each unit of balance.

A source that the branch queued counts its charge, and its rise fits the gain and loss budgets.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Along a run from genesis, the due credits are at most one largest balance per pending entry.

The preset orders its caps. -/
theorem dueConsolidationCredits_le_limit {g u : ForkedBeaconState preset}
    (run : Run config checks g u) (genesis : Genesis config checks g) (caps : CapOrder preset)
    (horizon : Nat) :
    dueConsolidationCredits u horizon ≤
      preset.PENDING_CONSOLIDATIONS_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  unfold dueConsolidationCredits
  split
  · rename_i electra
    have size := run.pendingConsolidations_size_le genesis electra
    have capped := run.effectiveBalance_capped genesis caps
    -- From Electra each effective balance is within the cap of a compounding validator.
    have largest : ∀ v ∈ u.state.validators.data,
        v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
      intro v member
      have bound := UInt64.le_iff_toNat_le.mp (capped v member)
      have order := UInt64.le_iff_toNat_le.mp caps.compounding
      simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte, getMaxEffectiveBalance]
        at bound
      split at bound <;> omega
    refine (List.sum_le_length_nsmul _ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ?_).trans ?_
    · intro term member
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp member
      cases found : u.state.validators.data[c.sourceIndex.toNat]? with
      | none => exact Nat.zero_le _
      | some v =>
        have bound := largest v (Array.mem_of_getElem? found)
        simp only
        split
        · exact (Nat.min_le_right _ _).trans bound
        · exact Nat.zero_le _
    · simp only [List.length_map, Array.length_toList, smul_eq_mul]
      exact Nat.mul_le_mul_right _ size
  · exact Nat.zero_le _

/-! ## The sources queued along a branch -/

/-- Each pending source of `s` was a pending source at `x`, or had no exit at `x`. -/
private def QueuedSince (x : ForkedBeaconState preset) {f : Fork} (s : BeaconState preset f) :
    Prop :=
  ∀ electra : .pectra ≤ f, ∀ c ∈ (s.pendingConsolidations electra).data.toList,
    (∃ d ∈ Internal.pendingQueue x, d.sourceIndex.toNat = c.sourceIndex.toNat) ∨
      ∀ u, x.state.validators.data[c.sourceIndex.toNat]? = some u →
        u.exitEpoch = FAR_FUTURE_EPOCH

/-- A step that keeps the queue keeps its sources queued since `x`. -/
private theorem QueuedSince.of_same {x : ForkedBeaconState preset} {f : Fork}
    {s t : BeaconState preset f} (same : SamePendingQueue s t) (holds : QueuedSince x s) :
    QueuedSince x t := fun electra => by
  unfold SamePendingQueue at same
  rw [same]
  exact holds electra

/-- A request queues only a source with no exit, which had no exit at `x` either. -/
private theorem QueuedSince.request {x : ForkedBeaconState preset} {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (life : RegistryLifecycle x.state s) (holds : QueuedSince x s)
    (ok : processConsolidationRequest config s electra request = .ok t) : QueuedSince x t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, targetIndex, _, accepted, queued⟩
  · exact holds
  · exact holds.of_same (QueueKept.compounding switched).queue
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have data := appendWithinLimit_data run.pendingOk
    have queueEq := (QueueKept.setValidator run.writtenOk).queue
    change run.written.pendingConsolidations = s.pendingConsolidations at queueEq
    intro witness c member
    change c ∈ run.pending.data.toList at member
    rw [data, Array.toList_push, queueEq] at member
    rcases List.mem_append.mp member with old | added
    · exact holds witness c old
    · -- The new source has no exit at `s`, so it had none at `x`.
      obtain rfl := List.mem_singleton.mp added
      refine .inr fun u found => ?_
      by_contra assigned
      obtain ⟨later, laterFound, kept⟩ := life.validators _ u found
      have same : later = source := Option.some.inj (laterFound.symm.trans accepted.sourceAt)
      exact assigned ((kept.exitEpoch assigned).symm.trans (same ▸ accepted.sourceStays))

/-- An epoch keeps the sources queued since `x`, since its pass only drops a front. -/
private theorem QueuedSince.epoch {x : ForkedBeaconState preset} {f : Fork}
    {s t : BeaconState preset f} (holds : QueuedSince x s)
    (ok : processEpoch config checks s = .ok t) : QueuedSince x t := by
  refine (processEpoch_trace ok).induction_on (fun _ a => QueuedSince x a) holds ?_
  intro k _ a b computed before
  have edge := EpochStage.action_cases.mp computed
  by_cases pass : k = .pendingConsolidations
  · subst pass
    intro electra c member
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    obtain ⟨_, -, -, queue⟩ := processPendingConsolidations_pass edge
    rw [queue] at member
    exact before electra c (List.mem_of_mem_drop member)
  · exact before.of_same (edge.samePendingQueue pass)

/-- A slot keeps the sources queued since `x`, with the epoch transition when it ends one. -/
private theorem QueuedSince.advance {x : ForkedBeaconState preset} {f : Fork}
    {s t : BeaconState preset f} (holds : QueuedSince x s)
    (ok : advanceSlot config checks s = .ok t) : QueuedSince x t := by
  obtain ⟨⟨next, nextOk, cached, cachedOk, epoched, epochedOk⟩, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cacheEq⟩ := processSlot_ok cachedOk
  have first : QueuedSince x cached := by rw [cacheEq]; exact holds
  obtain ⟨-, epochOk⟩ | ⟨-, rfl⟩ := epochIfLast_cases epochedOk
  · have done : QueuedSince x epoched := first.epoch epochOk
    exact done
  · exact first

/-- An upgrade keeps the sources queued since `x`: Electra starts the queue empty. -/
private theorem QueuedSince.upgrade {x pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : QueuedSince x pre.state) (ok : upgradeNext config checks pre = .ok post) :
    QueuedSince x post.val.state :=
  upgradeNext_pending (P := fun s => QueuedSince x s)
    (fun _ before electra => absurd electra (Nat.not_le_of_lt before))
    (fun _ empty electra c member => by
      rw [empty electra] at member
      cases member)
    (fun {_ _ _ _} electra later _ _ _ _ queue _ held witness c member => by
      rw [queue] at member
      exact held electra c member)
    (fun _ _ queue held _ c member => by
      rw [queue] at member
      exact held (by decide) c member)
    holds ok

/-- A step before PQ keeps the sources queued since `x`, from a state that `x` reaches. -/
private theorem QueuedSince.step {x u w : ForkedBeaconState preset}
    (step : Step config checks u w) (life : RegistryLifecycle x.state u.state)
    (holds : QueuedSince x u.state) : QueuedSince x w.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgraded⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (property := fun z => QueuedSince x z.state)
      (fun held stepOk => held.upgrade stepOk) (forked := ⟨_, advanced⟩) (holds.advance slotOk)
      upgraded
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    -- Before Electra there is no queue, and from it a block appends only through requests.
    intro electra
    exact (processBlock_kept (fun s => RegistryLifecycle x.state s ∧ QueuedSince x s)
      (fun h ok => ⟨h.1.trans (registryLifecycle_processConsolidationRequest ok),
        QueuedSince.request h.1 h.2 ok⟩)
      (fun queue life _ _ h => ⟨h.1.trans life, h.2.of_same queue.queue⟩) electra ⟨life, holds⟩
      run.processedOk).2 electra

/-- Along a run from `x` before PQ, each pending source was pending at `x` or had no exit there. -/
private theorem queuedSince_of_run {x u : ForkedBeaconState preset}
    (run : Run config checks x u) (early : u.fork < .pq) : QueuedSince x u.state := by
  induction run with
  | nil =>
    intro electra c member
    exact .inl ⟨c, by simpa [Internal.pendingQueue, electra] using member, rfl⟩
  | @snoc m n pre step ih =>
    have earlyM : m.fork < .pq := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    exact QueuedSince.step step (pre.registryLifecycle (.of_lt_pq earlyM)) (ih earlyM)

/-! ## The charges of the queued sources -/

/-- A position active at `x` and charged by the run loses at most its charge, down to its amount.

A charged position had no exit before its step, so it was not slashed there.

The run starts at a state reached from genesis, and ends before PQ and by epoch `high + 1`. -/
private theorem charge_fall_le_keyLoss_of_unset {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (early : u.fork < .pq)
    {high : Nat} (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : head.balanceEvents high = .ok events)
    (indexable : x.state.RegistryIndexable) {c : DepartureCharge}
    (member : c ∈ head.departureCharges) {v : Validator}
    (found : x.state.validators.data[c.index]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (farU : (getCurrentEpoch u.state).toNat < FAR_FUTURE_EPOCH.toNat) :
    effectiveAt x c.index - c.amount ≤ keyLoss x c.index events := by
  obtain ⟨a, b, pre, step, post, equal, va, -, before, -, unset, -, amount, -⟩ :=
    head.departure_charge_site c member
  let rest := (Run.nil.snoc step).append post
  have decomposed : pre.append rest = head := (pre.snoc_append_eq step post).symm.trans equal
  have earlyA : a.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) early
  have epochA := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  obtain ⟨va', at', life⟩ := (pre.registryLifecycle (.of_lt_pq earlyA)).validators c.index v found
  have same := Option.some.inj (at'.symm.trans before)
  subst same
  -- The validator has no exit at `a` and was activated by `x`, so it is active at `a`.
  have activeA : isActiveValidator va' (getCurrentEpoch a.state) = true := by
    have activation := life.activationEpoch (Consensus.Internal.assigned_of_active active)
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
    have epochX := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt] at active ⊢
    rw [activation, unset, far]
    rw [far] at farU
    omega
  -- A slashed validator has an exit, and this one has none at `a`.
  have unslashedA : va'.slashed = false := by
    cases flag : va'.slashed with
    | false => rfl
    | true =>
      exact absurd unset (run_slashed_exit_assigned (shared.append pre) genesis caps delay
        c.index va' before flag)
  rw [← decomposed] at replayed
  obtain ⟨prior, priorOk, rest', rfl⟩ := pre.balanceEvents_prefix rest high events replayed
  have numeric := toNat_toUInt64_of_indexable indexable (Array.getElem?_eq_some_iff.mp found).1
  have fall := effectiveFall_le_keyLoss_any_fork shared pre genesis caps aligned
    (.of_lt_pq earlyA) high (epochA.trans endEpoch) priorOk c.index.toUInt64 v va'
    (by rw [numeric]; exact found) (by rw [numeric]; exact before) active activeA unslashedA
  rw [numeric] at fall
  have baseline : effectiveAt a c.index = c.amount := by simp [effectiveAt, before, amount]
  rw [baseline] at fall
  exact fall.trans (keyLoss_le_append x c.index prior rest')

/-- The amounts of some charges, split by index over a set of indices, sum to at most all. -/
private theorem sum_filter_index_le (charges : List DepartureCharge) (indices : Finset Nat) :
    ∑ i ∈ indices, ((charges.filter fun c => decide (c.index = i)).map (·.amount)).sum ≤
      (charges.map (·.amount)).sum := by
  induction charges with
  | nil => simp
  | cons c rest ih =>
    have split : ∀ i, (((c :: rest).filter fun d => decide (d.index = i)).map (·.amount)).sum =
        (if c.index = i then c.amount else 0) +
          ((rest.filter fun d => decide (d.index = i)).map (·.amount)).sum := by
      intro i
      by_cases same : c.index = i <;> simp [same]
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib,
      Finset.sum_ite_eq indices c.index (fun _ => c.amount)]
    simp only [List.map_cons, List.sum_cons]
    have head : (if c.index ∈ indices then c.amount else 0) ≤ c.amount := by
      split <;> omega
    omega

open Apriori.Internal in
/-- Tokens held at different indices are different, so all of them are at most the issued ones. -/
private theorem sum_held_le (o : Ownership) (indices : Finset Nat) :
    ∑ i ∈ indices, (held o i).card ≤ o.issued.card := by
  rw [← Finset.card_biUnion (s := indices) (t := held o) fun i _ j _ different => by
    rw [Function.onFun, Finset.disjoint_left]
    intro token first second
    exact different (Option.some.inj
      ((Finset.mem_filter.mp first).2.symm.trans (Finset.mem_filter.mp second).2))]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)

/-! ## The reserve cut at the end of a branch -/

open Apriori.Internal in
/-- A reserved replay ends with a reserve cut of its final queue.

That queue names the final pending queue. -/
private theorem reservedReplay_finalCut {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {start finish : ForkedBeaconState preset}
    {startEpoch finishEpoch : Epoch}
    {eventPosition paymentPosition callPosition : Nat} {events : List (BalanceEvent preset)}
    {queue final : List TaggedEntry} {payments : List (TaggedEntry × Payment preset)}
    {allocations : List OwnedRelease} {calls : List (IndexedDepartureCall preset config)}
    {before after : Ownership}
    (history : ReservedReplay (config := config) (checks := checks) x high rounding start
      startEpoch finish finishEpoch eventPosition paymentPosition callPosition events queue final
      payments allocations calls before after) :
    ReserveCut x high finish finishEpoch (final.map (·.entry)) after ∧
      QueueErasure final (pendingQueue finish) := by
  induction history with
  | nil frame => exact ⟨frame.2.2.2.2.2.2.2.2, frame.2.2.2.2.2.2.1⟩
  | cons _ _ _ _ ih => exact ih

/-- The bound of both queues reads no PQ fork epoch. -/
private theorem queueChargeBound_withoutPq (gloas : Bool) (x : ForkedBeaconState preset)
    (high : Nat) :
    queueChargeBound config.withoutPq gloas x high = queueChargeBound config gloas x high := by
  have ceiling : stakeCeilingAtWith config.withoutPq gloas x high (driftHorizon x high + 1) =
      stakeCeilingAtWith config gloas x high (driftHorizon x high + 1) :=
    stakeCeilingWith_withoutPq _ _ _ _ _ _ _ _ _ _
  unfold queueChargeBound
  rw [ceiling]
  rfl

open Apriori.Internal in
/-- On a supported branch from Electra before PQ, the due credits at its end are bounded. -/
private theorem credits_le_of_supported {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    (electra : .pectra ≤ x.fork) (early : y.fork < .pq)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat) :
    dueConsolidationCredits y (driftHorizon y high) ≤
      gainBudgetWith (config := config) gloas x high +
        lossBudgetWith (config := config) gloas x high + queueChargeBound config gloas x high := by
  obtain ⟨genesis, _, caps, aligned, -, endEpoch, guard, -⟩ := id supported
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, delayTwo, _⟩ := id guard
    omega
  obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded_any_fork tail genesis high
  -- The release of the branch ends with an ownership that the gain budget funds.
  obtain ⟨calls, final, consumed, paidTags, selected, payments, fresh, tags, _, chosen, actual⟩ :=
    selectedInputs_of_run reservedReplay_slotStep blockReplay_proved shared tail high supported
      twoSlots events replayed electra
  obtain ⟨ledger, -⟩ := (LedgerCuts.ofStops tail fun i => Classical.choice
    (Stop.exists tail i)).roundLedger_closed_electraWith gloas shared supported electra twoSlots
  obtain ⟨_, _, owned, _, _, ⟨_, _, history, _⟩, _, _, _, _, _, issued, _⟩ :=
    releaseProducer_of_block blockReplay_proved (fun _ _ _ => depositExits_provedWith) g x y
      shared tail high supported twoSlots events replayed electra selected payments paidTags
      actual chosen final consumed calls fresh tags ledger
  obtain ⟨cut, erasure⟩ := reservedReplay_finalCut history
  have loss := lossCorrection_le_lossBudgetWith shared tail supported twoSlots bands replayed
  have charges := departureCharges_le_of_supported shared tail supported twoSlots electra
  have electraY : .pectra ≤ y.fork := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  have earlyX : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  have within := supported.within
  have epochXY := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have indexable := (run_justified_separated shared genesis).1.registryIndexable
  have invariantX := shared.pendingConsolidation_invariant genesis electra delay
    (fun late => absurd late (Nat.not_le_of_lt earlyX))
  have invariantY := (shared.append tail).pendingConsolidation_invariant genesis electraY delay
    (fun late => absurd late (Nat.not_le_of_lt early))
  have queued := queuedSince_of_run tail early electraY
  have capped := (shared.append tail).effectiveBalance_capped genesis caps
  have kept := (tail.withdrawalKept electra within).1
  have suffixEq : final.map (·.entry) = (y.state.pendingConsolidations electraY).data.toList := by
    have named := erasure
    simpa only [QueueErasure, pendingQueue, electraY, ↓reduceDIte] using named
  have queueX : pendingQueue x = (x.state.pendingConsolidations electra).data.toList := by
    simp only [pendingQueue, electra, ↓reduceDIte]
  -- Each due credit is at most the tokens held at its source, the charge of its exit by
  -- epoch `high + 3`, and the loss of that charge.
  let window := tail.departureCharges.filter fun c => decide (c.epoch ≤ high + 3)
  let extra (i : Nat) :=
    ((window.filter fun c => decide (c.index = i)).map (·.amount)).sum + lossAt x events i
  have each : ∀ c ∈ (y.state.pendingConsolidations electraY).data.toList,
      (match y.state.validators.data[c.sourceIndex.toNat]? with
        | some v =>
          if v.withdrawableEpoch.toNat ≤ (getCurrentEpoch y.state).toNat + driftHorizon y high + 1
          then min (actualBalanceAt y c.sourceIndex.toNat) v.effectiveBalance.toNat else 0
        | none => 0) ≤ (held owned c.sourceIndex.toNat).card + extra c.sourceIndex.toNat := by
    intro c member
    cases found : y.state.validators.data[c.sourceIndex.toNat]? with
    | none => exact Nat.zero_le _
    | some v =>
      simp only
      split
      case isFalse => exact Nat.zero_le _
      rename_i due
      have ends : v.withdrawableEpoch.toNat ≤ high + 3 := by
        simp only [driftHorizon] at due
        omega
      have inSuffix : ∃ d ∈ final.map (·.entry), d.sourceIndex.toNat = c.sourceIndex.toNat :=
        ⟨c, suffixEq ▸ member, rfl⟩
      have unretired : c.sourceIndex.toNat ∉ owned.retired := fun retired =>
        (cut.2.1 _ retired v found).2 inSuffix
      have relevant : FundingRelevant y (getCurrentEpoch y.state) (final.map (·.entry))
          c.sourceIndex.toNat := ⟨v, found, .inr (.inr inSuffix)⟩
      have capV := UInt64.le_iff_toNat_le.mp (capped v (Array.mem_of_getElem? found))
      have effectiveY : effectiveAt y c.sourceIndex.toNat = v.effectiveBalance.toNat := by
        simp [effectiveAt, found]
      by_cases inX : ∃ d ∈ pendingQueue x, d.sourceIndex.toNat = c.sourceIndex.toNat
      · by_cases initial : InitialPending x high c.sourceIndex.toNat
        · -- A source due at `x` holds tokens for its capped balance.
          have paid := cut.2.2.2.2.2.1 _ initial unretired relevant v found
          have capped : min (actualBalanceAt y c.sourceIndex.toNat) v.effectiveBalance.toNat ≤
              min (actualBalanceAt y c.sourceIndex.toNat)
                (withdrawalMaxEffectiveBalance preset y.fork v).toNat :=
            min_le_min (le_refl _) capV
          omega
        · -- A source pending at `x` but not due there withdraws no earlier at the end.
          exfalso
          obtain ⟨d, inside, same⟩ := inX
          obtain ⟨u, located, -, -, assigned⟩ := invariantX.2 d (queueX ▸ inside)
          rw [same] at located
          obtain ⟨w, later, rises, -⟩ := kept _ u located assigned
          obtain rfl : w = v := Option.some.inj (later.symm.trans found)
          refine initial ⟨d, inside, same, ?_⟩
          have rises := UInt64.le_iff_toNat_le.mp rises
          simp only [located, Option.map_some, Option.getD_some, horizonEnd, driftHorizon]
          omega
      · by_cases reference : NewReference x c.sourceIndex.toNat
        · -- A source active at `x` holds tokens for its rise over its original.
          have potentialPaid := cut.2.2.2.1 _ reference unretired relevant
          have original := ((cut.2.2.1 c.sourceIndex.toNat).1)
          have potentialY : v.effectiveBalance.toNat ≤ potential y c.sourceIndex.toNat := by
            simp [potential, found]
          -- Its exit was charged by the branch, with an exit within the window.
          cases located : x.state.validators.data[c.sourceIndex.toNat]? with
          | none => simp [NewReference, located] at reference
          | some u =>
            simp only [NewReference, located, Option.any_some, Bool.and_eq_true,
              Bool.not_eq_true', beq_iff_eq] at reference
            obtain ⟨⟨active, unslashed⟩, unset⟩ := reference
            obtain ⟨v', read, -, delayed, assigned⟩ := invariantY.2 c member
            rw [found, Option.some.injEq] at read
            subst read
            obtain ⟨charge, inside, index, epoch⟩ :=
              tail.departure_charge_of_assigned _ u v located found unset assigned within
            have farY : (getCurrentEpoch y.state).toNat < FAR_FUTURE_EPOCH.toNat := by omega
            have fall := charge_fall_le_keyLoss_of_unset shared genesis tail caps aligned delay
              early endEpoch replayed indexable inside (index ▸ located) active farY
            rw [index] at fall
            have lossEq : lossAt x events c.sourceIndex.toNat =
                keyLoss x c.sourceIndex.toNat events := by
              simp [lossAt, located, active, unslashed]
            have counted : charge.amount ≤
                ((window.filter fun d => decide (d.index = c.sourceIndex.toNat)).map
                  (·.amount)).sum := by
              refine List.le_sum_of_mem (List.mem_map.mpr ⟨charge, ?_, rfl⟩)
              simp only [window, List.mem_filter, decide_eq_true_eq]
              exact ⟨⟨inside, by omega⟩, index⟩
            simp only [extra]
            omega
        · -- A source that the branch queued had no exit at `x`, so it was not active there.
          have unset : ∀ u, x.state.validators.data[c.sourceIndex.toNat]? = some u →
              u.exitEpoch = FAR_FUTURE_EPOCH :=
            (queued c member).resolve_left inX
          have inactive : (x.state.validators.data[c.sourceIndex.toNat]?).all (fun initial =>
              !isActiveValidator initial (getCurrentEpoch x.state) &&
                !isActiveValidator initial (getPreviousEpoch x.state)) := by
            cases located : x.state.validators.data[c.sourceIndex.toNat]? with
            | none => rfl
            | some u =>
              have far := unset u located
              have unslashed : u.slashed = false := by
                cases flag : u.slashed
                · rfl
                · exact absurd far (run_slashed_exit_assigned shared genesis caps delay _ u
                    located flag)
              simp only [NewReference, located, Option.any_some, unslashed, far, beq_self_eq_true,
                Bool.not_false, Bool.and_true, Bool.not_eq_true] at reference
              have previous := UInt64.le_iff_toNat_le.mp (getPreviousEpoch_le x.state)
              have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
              simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, far] at reference
              simp only [Option.all_some, isActiveValidator, far, Bool.and_eq_true,
                Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
                UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
              omega
          have paid := cut.2.2.2.2.2.2.2.1 _ v found reference inX inactive
            (.inr (.inr ⟨inSuffix, inX⟩))
          have lower : min (actualBalanceAt y c.sourceIndex.toNat) v.effectiveBalance.toNat ≤
              max (effectiveAt y c.sourceIndex.toNat)
                (min (actualBalanceAt y c.sourceIndex.toNat)
                  (withdrawalMaxEffectiveBalance preset y.fork v).toNat) := by
            rw [effectiveY]
            exact (Nat.min_le_right _ _).trans (Nat.le_max_left _ _)
          omega
  -- The sources of the queue are distinct, so the credits sum over a set of positions.
  have distinct : ((y.state.pendingConsolidations electraY).data.toList.map
      fun c => c.sourceIndex.toNat).Nodup := by
    rw [show (fun c : PendingConsolidation => c.sourceIndex.toNat) =
      UInt64.toNat ∘ (·.sourceIndex) from rfl, ← List.map_map]
    exact invariantY.1.map (fun _ _ same => UInt64.toNat_inj.mp same)
  let sources := ((y.state.pendingConsolidations electraY).data.toList.map
    fun c => c.sourceIndex.toNat).toFinset
  have summed : dueConsolidationCredits y (driftHorizon y high) ≤
      ∑ i ∈ sources, ((held owned i).card + extra i) := by
    unfold dueConsolidationCredits
    simp only [electraY, ↓reduceDIte]
    rw [List.sum_toFinset _ distinct, List.map_map]
    exact List.sum_le_sum each
  have tokens := sum_held_le owned sources
  have charged := sum_filter_index_le window sources
  have losses := lossAt_sum_le indexable events sources
  have named : (window.map (·.amount)).sum = ((tail.departureCharges.filter fun c =>
      decide (c.epoch ≤ high + 3)).map (·.amount)).sum := rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at summed
  omega

/-- The upgrade to PQ keeps the due credits when no pending source moves into the window.

Each unslashed pending source withdraws by the epoch plus the delay of unregistered validators. -/
private theorem dueConsolidationCredits_upgradeToPq_le_of_fits {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (horizon : Nat)
    (fits : ∀ c ∈ (pre.pendingConsolidations (by decide)).data.toList, ∀ v,
      pre.validators.data[c.sourceIndex.toNat]? = some v → v.slashed = false →
        v.withdrawableEpoch.toNat ≤
          (getCurrentEpoch pre).toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    dueConsolidationCredits (⟨.pq, post⟩ : ForkedBeaconState preset) horizon ≤
      dueConsolidationCredits (⟨.hegota, pre⟩ : ForkedBeaconState preset) horizon := by
  have size := upgradeToPq_validators_size upgraded
  have late : Fork.pectra ≤ Fork.pq := by decide
  have early : Fork.pectra ≤ Fork.hegota := by decide
  unfold dueConsolidationCredits
  dsimp only
  simp only [late, early, dite_true, pendingConsolidations_upgradeToPq upgraded late early,
    actualBalanceAt_upgradeToPq upgraded, getCurrentEpoch_upgradeToPq upgraded]
  refine sum_map_le _ _ _ _ rfl fun i h₁ h₂ => ?_
  have member : (pre.pendingConsolidations early).data.toList[i] ∈
      (pre.pendingConsolidations early).data.toList := List.getElem_mem h₂
  generalize (pre.pendingConsolidations early).data.toList[i] = c at member ⊢
  by_cases inside : c.sourceIndex.toNat < pre.validators.data.size
  · rw [Array.getElem?_eq_getElem (size ▸ inside), Array.getElem?_eq_getElem inside]
    have holds := migrated_getElem upgraded _ inside (size ▸ inside)
    have facts := migrated_facts holds
    obtain ⟨lower, moved⟩ := holds.withdrawableEpoch_le
    -- A migrated source keeps its withdrawable epoch.
    have kept : post.validators.data[c.sourceIndex.toNat].withdrawableEpoch.toNat =
        pre.validators.data[c.sourceIndex.toNat].withdrawableEpoch.toNat := by
      cases flag : pre.validators.data[c.sourceIndex.toNat].slashed
      · have bound := fits c member _ (Array.getElem?_eq_getElem inside) flag
        omega
      · unfold PqMigrated at holds
        split at holds
        · rw [holds]
        · rw [holds.2]
          simp [flag]
    dsimp only
    simp only [kept, facts.1]
    exact le_refl _
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- From Electra, the credits due at the PQ entry state are at most a bound read at `x`.

Each consolidation backlog of the run fits the delay of unregistered validators.

The bound is twice the gain budget, the loss budget, and the bound of both queues. -/
theorem dueConsolidationCredits_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and one increment is within the upward band.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (bands : preset.IncrementWithinUpwardBand)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- Assume that each consolidation backlog of the run before PQ fits the unregistered delay.
    (backlog : (shared.append tail).ConsolidationBacklogsBounded)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    dueConsolidationCredits t (driftHorizon t high) ≤
      2 * gainBudgetWith (config := config) true x high +
        lossBudgetWith (config := config) true x high + queueChargeBound config true x high := by
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  -- The slot that enters PQ is at the PQ fork epoch or later.
  have atFork : config.PQ_FORK_EPOCH.toNat ≤ (getCurrentEpoch t.state).toNat :=
    ((Step.slot crossing).chainStep.epoch_of_pq (.inl early)).resolve_left
      (Nat.not_lt_of_le entered)
  subst same
  -- The Heze state meets the bound under the configuration without PQ.
  have bound := credits_le_of_supported (config := config.withoutPq) _ _ supported twoSlots bands
    electra (show Fork.hegota < .pq by decide) below
  rw [gainBudgetWith_withoutPq, lossBudgetWith_withoutPq, queueChargeBound_withoutPq] at bound
  have fits : ∀ c ∈ (pre.pendingConsolidations (by decide)).data.toList, ∀ v,
      pre.validators.data[c.sourceIndex.toNat]? = some v → v.slashed = false →
        v.withdrawableEpoch.toNat ≤ (getCurrentEpoch pre).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
      obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := id supported.2.2.2.2.2.2.1
      exact Nat.lt_of_lt_of_le (by decide) delay
    -- Before PQ, an unslashed pending source withdraws by the earliest consolidation epoch.
    have ordered := ((shared.withoutPq twoSlots
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early)).append
      ((tail.withoutPq twoSlots early).snoc (.slot slot))).pendingConsolidationsOrdered_of_lt_pq
        supported.1 delay (show Fork.hegota < .pq by decide)
    -- The backlog of the last state before the slot fits, and the slot and upgrades carry it.
    obtain ⟨advanced, advancedOk, upgradedOk⟩ := bind_ok_iff.mp slot
    have start : BacklogAt config advanced := fun electra before => .inr (by
      rw [advanceSlot_earliest advancedOk]
      exact backlog.last electra before)
    have carried : BacklogAt config pre := processUpgrades_induction
      (config := config.withoutPq)
      (property := fun z => BacklogAt config z.state)
      (fun held stepOk => upgradeNext_pending (P := fun s => BacklogAt config s)
        (fun _ before electra => absurd electra (Nat.not_le_of_lt before))
        (fun _ empty electra _ => .inl (empty electra))
        (fun {_ _ _ _} electra _ _ _ _ _ queue earliest held witness early => by
          rcases held electra (Nat.lt_of_le_of_lt (Nat.le_refl _) ‹_›) with empty | fits
          · exact .inl (by rw [queue]; exact empty)
          · exact .inr (by rw [earliest]; exact fits))
        (fun _ _ _ _ _ late => absurd late (Nat.lt_irrefl _)) held stepOk)
      (forked := ⟨s.fork, advanced⟩) start upgradedOk
    intro c member v found unslashed
    have opened := ((ordered.2 (show Fork.pectra ≤ Fork.hegota by decide)).2 c member v
      found).1 unslashed
    have room := (carried (show Fork.pectra ≤ Fork.hegota by decide)
      (show Fork.hegota < Fork.pq by decide)).resolve_left (List.ne_nil_of_mem member)
    have epoch := getCurrentEpoch_upgradeToPq upgraded
    change config.PQ_FORK_EPOCH.toNat ≤ (getCurrentEpoch post).toNat at atFork
    rw [epoch] at atFork
    change v.withdrawableEpoch.toNat ≤
      (pre.earliestConsolidationEpoch (by decide)).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat at opened
    omega
  have upgrade := dueConsolidationCredits_upgradeToPq_le_of_fits upgraded
    (driftHorizon (⟨.pq, post⟩ : ForkedBeaconState preset) high) fits
  rw [driftHorizon_upgradeToPq upgraded] at upgrade ⊢
  omega

end EthLib.Consensus.DirectSafety
