module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Assembly

/-!
# The original baseline

Along a branch the original effective balance of a key only drops.

It stays within one increment of the effective balance after its first drop.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Classical Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

/-! ## Lowering the original baseline -/

/-- The paid reserve split `P = max(e, b) = R + C` keeps `R` nonincreasing.

Here `R' = min(R, P')`, with `P'` read at `u`.

Only the original baselines change. -/
def lowerOriginal (o : Ownership) (u : ForkedBeaconState preset) : Ownership :=
  { o with original := fun i => min (o.original i) (max (effectiveAt u i) (actualBalanceAt u i)) }

/-- The lowering mints, moves, retires and endpoints nothing, and only lowers original baselines. -/
private theorem lowerOriginal_frame (o : Ownership) (u : ForkedBeaconState preset) :
    (lowerOriginal o u).issued = o.issued ∧ (lowerOriginal o u).owner = o.owner ∧
    (lowerOriginal o u).endpoint = o.endpoint ∧ (lowerOriginal o u).retired = o.retired ∧
    (∀ i, (lowerOriginal o u).original i ≤ o.original i) ∧
    (OwnershipValid o → OwnedFrame o (lowerOriginal o u)) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => Nat.min_le_left _ _, fun valid =>
    ⟨valid, valid, rfl, fun _ => .inl rfl, Finset.Subset.refl _, rfl,
      fun _ => Nat.min_le_left _ _⟩⟩

/-- Lowering at the cut's own state keeps the cut. -/
private theorem reserveCut_lowerOriginal {x : ForkedBeaconState preset} {high : Nat}
    {u : ForkedBeaconState preset} {demandEpoch : Epoch} {suffix : List PendingConsolidation}
    {o : Ownership} (reserve : ReserveCut x high u demandEpoch suffix o) :
    ReserveCut x high u demandEpoch suffix (lowerOriginal o u) := by
  obtain ⟨valid, wasRetired, original, reference, rest⟩ := reserve
  -- Only the reference clause has the original baseline on its larger side.
  refine ⟨valid, wasRetired, fun i => ⟨(Nat.min_le_left _ _).trans (original i).1,
    fun notReference => ?_⟩, fun i ref notRetired relevant => ?_, rest⟩
  · show min (o.original i) _ = 0
    rw [(original i).2 notReference, Nat.zero_min]
  · have old := reference i ref notRetired relevant
    -- The lowered value is either the old one or the funding value itself.
    --
    -- That funding value is the larger of the effective balance and the balance at `u`.
    --
    -- It is at least the potential, which caps the balance before it takes the larger.
    --
    -- The potential is at most the funding value, since the capped balance is at most the balance.
    have capped : potential u i ≤ max (effectiveAt u i) (actualBalanceAt u i) := by
      unfold potential effectiveAt
      cases u.state.validators.data[i]? <;> simp
      omega
    show potential u i ≤
      min (o.original i) (max (effectiveAt u i) (actualBalanceAt u i)) + (held o i).card
    omega

/-- Lowering at a state is a reserved frame from that state to itself. -/
private theorem reservedFrame_lowerOriginal {x u : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {epoch : Epoch} {queue : List TaggedEntry} {owned : Ownership}
    (reserve : ReserveCut x high u epoch (queue.map (·.entry)) owned)
    (assignment : AssignmentCut rounding queue owned)
    (erasure : QueueErasure queue (pendingQueue u)) :
    ReservedFrame (config := config) (checks := checks) x high rounding
      u u epoch epoch queue owned (lowerOriginal owned u) :=
  ⟨.nil, UInt64.le_refl _, (lowerOriginal_frame owned u).2.2.2.2.2 reserve.1, assignment,
    assignmentCut_transport assignment (lowerOriginal_frame owned u).2.2.2.2.1
      (List.Sublist.refl _),
    erasure, erasure, reserve, reserveCut_lowerOriginal reserve⟩

/-- A downward effective-balance update rounds the balance down. -/
private theorem effective_drop_balance_lt {fork : Fork} {s t : BeaconState preset fork}
    -- The effective-balance updates take `s` to `t`.
    (ok : processEffectiveBalanceUpdates s = .ok t)
    -- Each effective balance at `s` is within its cap, which rules out the capped branch.
    (caps : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork v)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) (i : Nat)
    -- The effective balance of key `i` drops from `s` to `t`.
    (drop : effectiveAt ⟨fork, t⟩ i < effectiveAt ⟨fork, s⟩ i) :
    -- Afterwards the balance, read at `s`, is below the new effective balance plus one increment.
    actualBalanceAt ⟨fork, s⟩ i <
      effectiveAt ⟨fork, t⟩ i + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  cases read : s.balances.data[i]? with
  | none => simp only [actualBalanceAt, read, Option.map_none, Option.getD_none]; omega
  | some b =>
    cases found : s.validators.data[i]? with
    | none => simp [effectiveAt, found] at drop
    | some v =>
      obtain ⟨e, after, updated⟩ :=
        processEffectiveBalanceUpdates_effectiveBalance_eq ok found read
      have cap := UInt64.le_iff_toNat_le.mp (caps v (Array.mem_of_getElem? found))
      simp only [effectiveAt, after, found, Option.map_some, Option.getD_some] at drop ⊢
      simp only [actualBalanceAt, read, Option.map_some, Option.getD_some]
      rcases updatedEffectiveBalance_cases updated with same | rounded
      · subst same
        exact absurd drop (Nat.lt_irrefl _)
      · have r := toNat_rounded (preset := preset) (balance := b)
        have m1 := Nat.mod_lt b.toNat increment
        have m2 := Nat.mod_le b.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        rw [rounded, UInt64.min_def] at drop ⊢
        by_cases small : b - b % preset.EFFECTIVE_BALANCE_INCREMENT ≤
            maxEffectiveBalanceAtFork preset fork v
        · rw [ite_eq_left small] at drop ⊢
          rw [r]
          omega
        · rw [ite_eq_right small] at drop
          omega

/-- The epoch suffix after the pending consolidations.

Its payments stage keeps the validators and the balances.

Its effective-balance update gives the same result when it runs on the consolidation output.

Its later stages keep the validators and the balances. -/
private theorem epochSuffix_effective {fork : Fork} {consolidated z : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.middleStages ++ EpochStage.tailStages) consolidated z) :
    ∃ after, processEffectiveBalanceUpdates consolidated = .ok after ∧
      z.validators = after.validators ∧ z.balances = consolidated.balances := by
  change EpochTrace _ (EpochStage.stagesAfter .pendingConsolidations) _ _ at trace
  -- The payments come right after the consolidations.
  obtain ⟨_, paid, empty, payOk, trace⟩ := trace.cut_after (last := .payments) (by decide)
  change EpochTrace _ [] _ _ at empty
  cases empty
  obtain ⟨ready, _, between, updated, rest⟩ :=
    trace.cut_after (last := .effectiveBalances) (by decide)
  -- The payments and the stages up to the update keep the registry and the balances.
  have payEdge := EpochStage.action_cases.mp payOk
  have betweenSame := sameBalancesRegistryScores_between between
  have validators : ready.validators = consolidated.validators :=
    betweenSame.2.1.trans (payEdge.validators_eq ⟨nofun, nofun, nofun⟩)
  have balances : ready.balances = consolidated.balances :=
    betweenSame.1.trans (payEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩)
  have updatedOk : processEffectiveBalanceUpdates _ = .ok _ :=
    EpochStage.action_cases.mp updated
  -- The update reads only the registry and the balances.
  have resultOk := processEffectiveBalanceUpdates_congr validators.symm balances.symm updatedOk
  have late := balanceDrift_late rest
  exact ⟨_, resultOk, late.1,
    late.2.trans ((processEffectiveBalanceUpdates_balances updatedOk).trans balances)⟩

/-- The whole-epoch reserved replay on the same hypotheses, then the lowering at its end `z`. -/
theorem reservedReplay_epochNext_lowered {fork : Fork}
    {s reset deposited consolidated z : BeaconState preset fork}
    {next : Epoch}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The registry of `s` has at most 2 ^ 64 entries.
    (indexable : s.RegistryIndexable)
    (positive : config.WithdrawalDelayPositive)
    -- The registry and the balances of `s` have one entry for each validator.
    (matched : BalancesMatch s)
    -- The stages before the pending deposits take `s` to `reset`, with the rewards replayed.
    (epoch : ReplayedPrefix config checks s reset)
    -- The pending deposits take `reset` to `deposited`.
    (depositsOk : EpochStage.Edge config checks .pendingDeposits reset deposited)
    -- The pending consolidations take `deposited` to `consolidated`.
    (consolidationsOk : EpochStage.Edge config checks .pendingConsolidations deposited consolidated)
    -- The stages after the pending consolidations take `consolidated` to `z`.
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.middleStages ++ EpochStage.tailStages) consolidated z)
    -- The reserve cut holds at `s` for its current epoch, the queued entries and `owned`.
    (reserve : ReserveCut x high ⟨fork, s⟩ (getCurrentEpoch s) (queue.map (·.entry)) owned)
    -- The assignment cut holds for the tagged queue and `owned`.
    (assignment : AssignmentCut rounding queue owned)
    -- The tagged queue erases to the actual queue of `s`.
    (erasure : QueueErasure queue (pendingQueue ⟨fork, s⟩))
    -- Each token of `owned` was issued before the event and the payment the replay starts at.
    (prior : OwnershipBefore eventPosition paymentPosition owned)
    -- Each retired source of `owned` has an assigned activation epoch at `s`.
    (retired : RetiredActivated s owned.retired)
    -- The endpoint cover holds at `s` for `owned`.
    (startCover : EndpointCoverAll x ⟨fork, s⟩ owned)
    -- The future cover holds at `s` for `owned`.
    (startFuture : FutureEffectiveCover x ⟨fork, s⟩ owned)
    -- The registry of `s` extends that of `x`, with each assigned epoch kept.
    (startLife : RegistryLifecycle x.state s)
    -- The current epoch of `x` is before the far future.
    (startFinite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH)
    -- The current epoch of `x` is at most that of `s`.
    (startCurrent : getCurrentEpoch x.state ≤ getCurrentEpoch s)
    -- The consolidation queue of `s` is ordered, and no source can withdraw by its current epoch.
    (ordered : PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s)
    -- Each validator of `s` can withdraw no earlier than it exits.
    (exits : ExitsOrdered s)
    -- The current epoch of `s` is before the far future.
    (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    -- Each assigned exit of `s` is at least the withdrawal delay before its withdrawal.
    (delayed : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat)
    -- The withdrawal delay is at least two epochs.
    (delayTwo : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The epoch `next` is the current epoch of `s` plus one, without overflow.
    (nextOk : Uint64.addChecked (getCurrentEpoch s) 1 = .ok next)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Each effective balance of `s` is at most the validator's largest effective balance.
    (caps : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork v)
    -- The sources of the tagged queue are distinct.
    (unique : (queue.map (fun tag => tag.entry.sourceIndex)).Nodup)
    -- Each queued source differs from its target.
    (apart : ∀ tag ∈ queue, tag.entry.sourceIndex ≠ tag.entry.targetIndex)
    -- Each queued source is in the registry of `s`, with an assigned activation epoch.
    (sources : ∀ tag ∈ queue, ∃ w, s.validators.data[tag.entry.sourceIndex.toNat]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The source of each initial tag has no original stake in `owned`.
    (initialZero : ∀ tag ∈ queue, ∀ n, tag.tag = .initial n →
      owned.original tag.entry.sourceIndex.toNat = 0)
    -- A key slashed at `x` with an assigned exit stays so at `deposited`.
    (slashedSpan : ∀ (i : Nat) (v w : Validator), x.state.validators.data[i]? = some v →
      deposited.validators.data[i]? = some w → v.slashed = true →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
          -- Its withdrawable epoch does not decrease.
          v.withdrawableEpoch ≤ w.withdrawableEpoch)
    -- The next epoch is within the window.
    (horizon : next.toNat ≤ horizonEnd x high)
    -- The consolidation queue of `x` is ordered, and no source can withdraw by its current epoch.
    (orderedX : PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state)
    -- Each slashed key of `x` has an assigned exit.
    (slashedExit : ∀ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v →
      v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (assignedSpan : .pectra ≤ x.fork → ∀ (i : Nat) (v w : Validator),
      x.state.validators.data[i]? = some v → deposited.validators.data[i]? = some w →
        v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.withdrawableEpoch ≤ w.withdrawableEpoch)
    -- Each queued entry was queued at `x`, or its source is absent or has no exit at `x`.
    (provenance : ∀ c ∈ queue.map (·.entry), c ∈ pendingQueue x ∨
      (x.state.validators.data[c.sourceIndex.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH)) :
        -- The tagged pass at `next` takes `deposited` to `u` and leaves the queue `suffix`.
        ∃ u suffix consumed payments allocations final,
          TaggedPass next deposited queue u suffix consumed payments ∧
          -- After the pending consolidations, the registry and the balances are those of `u`.
          consolidated.validators = u.validators ∧ consolidated.balances = u.balances ∧
          -- The reserved replay runs from `s` to `z`, from `owned` to the lowered `final`.
          ReservedReplay (config := config) (checks := checks) x high rounding
            ⟨fork, s⟩ (getCurrentEpoch s) ⟨fork, z⟩ next eventPosition paymentPosition
            callPosition
            -- Its events are the rewards, the slashings, the deposits and the consolidations.
            (epoch.recorded ++
              [{ source := .slashings
                 before := ⟨fork, epoch.registered⟩
                 after := ⟨fork, epoch.slashed⟩
                 creditLimit := 0
                 debitLimit := epoch.limit }] ++
              if electra : .pectra ≤ fork then
                [{ source := .deposits
                   before := ⟨fork, reset⟩
                   after := ⟨fork, deposited⟩
                   creditLimit := consumedDeposits reset deposited electra
                   debitLimit := 0 },
                { source := .consolidations
                  before := ⟨fork, deposited⟩
                  after := ⟨fork, consolidated⟩
                  creditLimit := consumedConsolidations deposited consolidated electra
                  debitLimit := consumedConsolidations deposited consolidated electra }]
              else [])
            queue suffix payments allocations [] owned
              (lowerOriginal final ⟨fork, z⟩) ∧
          -- The rest of the epoch is a reserved frame at `next`, from `final` to its lowered form.
          ReservedFrame (config := config) (checks := checks) x high rounding
            ⟨fork, consolidated⟩ ⟨fork, z⟩ next next suffix final
              (lowerOriginal final ⟨fork, z⟩) ∧
          -- Each token of the lowered `final` was issued before the event and payment it ends at.
          OwnershipBefore (eventPosition + (epoch.recorded.length + 3))
            (paymentPosition + payments.length) (lowerOriginal final ⟨fork, z⟩) ∧
          -- Each retired source of the lowered `final` has an assigned activation epoch at `z`.
          RetiredActivated z (lowerOriginal final ⟨fork, z⟩).retired ∧
          -- The endpoint cover holds at `z` for the lowered `final`.
          EndpointCoverAll x ⟨fork, z⟩ (lowerOriginal final ⟨fork, z⟩) ∧
          -- The future cover holds at `z` for the lowered `final`.
          FutureEffectiveCover x ⟨fork, z⟩ (lowerOriginal final ⟨fork, z⟩) ∧
          -- With a positive increment, the bound on original baselines carries over for any `down`.
          (0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat → ∀ down : Nat → Prop,
            -- Each baseline of `owned` is at most the effective balance at `s` plus the term below.
            (∀ i, owned.original i ≤ effectiveAt ⟨fork, s⟩ i +
              -- One increment is added when `down` holds.
              (if down i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) →
            -- Each lowered baseline is at most the effective balance at `z` plus the term below.
            ∀ i, (lowerOriginal final ⟨fork, z⟩).original i ≤ effectiveAt ⟨fork, z⟩ i +
              -- One increment is added when `down` holds or the effective balance dropped.
              (if down i ∨ effectiveAt ⟨fork, z⟩ i < effectiveAt ⟨fork, s⟩ i then
                preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) := by
  -- A lowered value is at most the old one, or after a drop below the new one plus an increment.
  obtain ⟨u, suffix, consumed, payments, allocations, final, pass, validators, balances, history,
      frame, counted, retiredZ, coverZ, futureZ⟩ :=
    reservedReplay_epochNext (callPosition := callPosition) electra indexable positive matched
      epoch
      depositsOk consolidationsOk
      trace reserve assignment erasure prior retired startCover startFuture startLife startFinite
      startCurrent ordered exits finite delayed delayTwo nextOk twoSlots caps
      unique apart sources initialZero slashedSpan horizon orderedX slashedExit assignedSpan
      provenance
  -- The lowering frame at `z` is appended to the replay and to its suffix frame.
  have lower := reservedFrame_lowerOriginal (config := config) (checks := checks)
    frame.2.2.2.2.2.2.2.2 frame.2.2.2.2.1 frame.2.2.2.2.2.2.1
  refine ⟨u, suffix, consumed, payments, allocations, final, pass, validators, balances, ?_,
    frame.trans lower, counted, retiredZ, coverZ, futureZ, ?_⟩
  · simpa only [List.append_nil] using history.append (ReservedReplay.nil lower)
  · intro increment down before i
    -- The prefix keeps effective balances and caps up to the consolidation output.
    have prefixOk := epoch.epochBeforePayments depositsOk consolidationsOk
    have kept := effectiveKept_epochBeforePayments prefixOk
    have capsC := capped_epochBeforePayments prefixOk caps
    obtain ⟨q, updated, zValidators, zBalances⟩ := epochSuffix_effective trace
    have lowered : final.original i ≤ owned.original i := history.counters_original.2.2.1 i
    have zEffective : effectiveAt ⟨fork, z⟩ i = effectiveAt ⟨fork, q⟩ i := by
      simp only [effectiveAt, zValidators]
    have zBalance : actualBalanceAt ⟨fork, z⟩ i = actualBalanceAt ⟨fork, consolidated⟩ i := by
      simp only [actualBalanceAt, zBalances]
    have prior := before i
    show min (final.original i) (max (effectiveAt ⟨fork, z⟩ i) (actualBalanceAt ⟨fork, z⟩ i)) ≤ _
    by_cases drop : effectiveAt ⟨fork, z⟩ i < effectiveAt ⟨fork, s⟩ i
    · have inside : i < s.validators.data.size := by
        by_contra outside
        have none : s.validators.data[i]? = none :=
          Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt outside)
        simp [effectiveAt, none] at drop
      have same := kept i inside
      have dropC : effectiveAt ⟨fork, q⟩ i < effectiveAt ⟨fork, consolidated⟩ i := by omega
      have bound := effective_drop_balance_lt updated capsC increment i dropC
      rw [ite_eq_left (Or.inr drop)]
      omega
    · by_cases flagged : down i
      · rw [ite_eq_left (Or.inl flagged)]
        rw [ite_eq_left flagged] at prior
        omega
      · rw [ite_eq_right (fun h => h.elim flagged drop)]
        rw [ite_eq_right flagged] at prior
        omega

/-! ## The carried bound and the assignment premise -/

/-- The carried bound: each original baseline is at most the effective balance at the run's end.

A key with a first drop on the run may exceed it by one increment. -/
def OriginalDown {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (o : Ownership) : Prop :=
  ∀ i, o.original i ≤ effectiveAt y i +
    (if FirstDown tail i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)

/-- A first drop is any drop: the earliest one has no drop before it. -/
private theorem firstDown_iff_pathDrop {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (i : Nat) :
    FirstDown tail i ↔ PathDrop tail.balancePath i := by
  constructor
  · rintro ⟨j, a, b, one, two, less, _⟩
    exact ⟨j, a, b, one, two, less⟩
  · intro exists'
    obtain ⟨a, b, one, two, less⟩ := Nat.find_spec exists'
    refine ⟨Nat.find exists', a, b, one, two, less, ?_⟩
    intro k u v earlier ku kv
    by_contra up
    exact Nat.find_min exists' earlier ⟨u, v, ku, kv, by omega⟩

private theorem pathDrop_append_left {path more : List (ForkedBeaconState preset)} {i : Nat}
    (drop : PathDrop path i) : PathDrop (path ++ more) i := by
  obtain ⟨j, a, b, one, two, less⟩ := drop
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp two
  refine ⟨j, a, b, ?_, ?_, less⟩
  · rw [List.getElem?_append_left (by omega)]
    exact one
  · rw [List.getElem?_append_left inside]
    exact two

/-- Two paths that meet at one state drop together exactly where one of them drops. -/
private theorem pathDrop_append_iff {path more : List (ForkedBeaconState preset)} {i : Nat}
    {c : ForkedBeaconState preset} (last : path.getLast? = some c) (head : more.head? = some c) :
    PathDrop (path ++ more) i ↔ PathDrop path i ∨ PathDrop more i := by
  constructor
  · rintro ⟨j, a, b, one, two, less⟩
    have lastAt : path[path.length - 1]? = some c := by
      rw [← List.getLast?_eq_getElem?]
      exact last
    have headAt : more[0]? = some c := by
      rw [← List.head?_eq_getElem?]
      exact head
    have nonempty : 0 < path.length := by
      cases path with
      | nil => simp at last
      | cons _ _ => simp
    by_cases early : j + 1 < path.length
    · left
      refine ⟨j, a, b, ?_, ?_, less⟩
      · rwa [List.getElem?_append_left (by omega)] at one
      · rwa [List.getElem?_append_left early] at two
    · by_cases late : path.length ≤ j
      · right
        refine ⟨j - path.length, a, b, ?_, ?_, less⟩
        · rwa [List.getElem?_append_right late] at one
        · rw [List.getElem?_append_right (by omega)] at two
          rwa [show j + 1 - path.length = j - path.length + 1 by omega] at two
      · exfalso
        have atJ : j = path.length - 1 := by omega
        rw [List.getElem?_append_left (by omega), atJ, lastAt] at one
        rw [List.getElem?_append_right (by omega),
          show j + 1 - path.length = 0 by omega, headAt] at two
        cases one
        cases two
        exact Nat.lt_irrefl _ less
  · rintro (drop | ⟨j, a, b, one, two, less⟩)
    · exact pathDrop_append_left drop
    · refine ⟨path.length + j, a, b, ?_, ?_, less⟩
      · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact one
      · rw [List.getElem?_append_right (by omega),
          show path.length + j + 1 - path.length = j + 1 by omega]
        exact two

/-- A first drop of a prefix is a first drop of every extension. -/
private theorem firstDown_append {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (rest : Run config checks m y) (i : Nat)
    (drop : FirstDown pre i) : FirstDown (pre.append rest) i := by
  rw [firstDown_iff_pathDrop] at drop ⊢
  rw [Run.balancePath_append]
  exact pathDrop_append_left drop

/-- A drop in the whole run is a drop in the prefix or in the last step. -/
private theorem firstDown_snoc_iff {x m n : ForkedBeaconState preset}
    (pre : Run config checks x m) (step : Step config checks m n) (i : Nat) :
    FirstDown (pre.snoc step) i ↔ FirstDown pre i ∨ StepDrop step i := by
  rw [firstDown_iff_pathDrop, firstDown_iff_pathDrop]
  exact pathDrop_append_iff (Run.balancePath_ends pre).2 (Step.balancePath_ends step).1

/-- Base of the carried bound, from the original baselines of the initial ownership. -/
theorem originalDown_initial {x : ForkedBeaconState preset} {high : Nat} {o : Ownership}
    (initial : OwnedInitial x high o) : OriginalDown (Run.nil : Run config checks x x) o := by
  intro i
  rw [initial.2.2.2.2.2 i]
  split <;> (split <;> omega)

/-- A block step keeps the bound: effective balances are kept and original baselines only drop. -/
theorem originalDown_block {x : ForkedBeaconState preset} {fork : Fork}
    {m n : BeaconState preset fork}
    (pre : Run config checks x ⟨fork, m⟩) (step : Step config checks ⟨fork, m⟩ ⟨fork, n⟩)
    {o o' : Ownership} (down : OriginalDown pre o) (kept : EffectiveKept m n)
    (lower : ∀ i, o'.original i ≤ o.original i) : OriginalDown (pre.snoc step) o' := by
  intro i
  have d := down i
  have l := lower i
  have effective : effectiveAt ⟨fork, m⟩ i ≤ effectiveAt ⟨fork, n⟩ i := by
    by_cases inside : i < m.validators.data.size
    · exact (kept i inside).ge
    · have none : m.validators.data[i]? = none :=
        Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt inside)
      simp [effectiveAt, none]
  by_cases f : FirstDown pre i
  · rw [ite_eq_left f] at d
    rw [ite_eq_left ((firstDown_snoc_iff pre step i).mpr (.inl f))]
    omega
  · rw [ite_eq_right f] at d
    split <;> omega

/-- A slot step keeps the bound, given the effective-balance bound of the slot replay. -/
theorem originalDown_slot {x m n : ForkedBeaconState preset}
    -- A run leads from `x` to `m`, then a step from `m` to `n`.
    (pre : Run config checks x m) (step : Step config checks m n) {o o' : Ownership}
    -- The carried bound holds for the ownership `o` along the run.
    (down : OriginalDown pre o)
    -- The replay of the step carries any bound on the keys of a set `down` from `o` to `o'`.
    (bound : ∀ down : Nat → Prop,
      -- Each original of `o` is at most the effective balance at `m`, one increment more in `down`.
      (∀ i, o.original i ≤ effectiveAt m i +
        (if down i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) →
      -- Each original of `o'` is then at most that at `n`, one more in `down` or on a step drop.
      ∀ i, o'.original i ≤ effectiveAt n i +
        (if down i ∨ StepDrop step i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) :
    -- The carried bound holds for `o'` along the run extended by the step.
    OriginalDown (pre.snoc step) o' := by
  intro i
  have h := bound (FirstDown pre) down i
  by_cases f : FirstDown pre i ∨ StepDrop step i
  · rw [ite_eq_left f] at h
    rw [ite_eq_left ((firstDown_snoc_iff pre step i).mpr f)]
    exact h
  · rw [ite_eq_right f] at h
    omega

/-- A key whose exit a step assigns, after a first drop, is a source-falling key. -/
theorem RoundLedgerWith.sourceFalling_of_firstDown {gloas : Bool}
    {g x y m n : ForkedBeaconState preset} {high : Nat} {tail : Run config checks x y}
    -- The branch `tail` has a round ledger, with the budgets of the Gloas flag.
    (ledger : RoundLedgerWith gloas tail high)
    -- A run from `g` reaches `x`.
    (shared : Run config checks g x)
    -- The branch is supported, with the same flag.
    (supported : SupportedWith gloas shared tail high)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The branch splits into a run `pre` to `m`, a step to `n` and a run `rest` to `y`.
    (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n y)
    -- The run `pre`, the step and the run `rest` in turn make up the branch `tail`.
    (split : (pre.snoc step).append rest = tail)
    -- The key `i` is the validator `v` at `m`.
    (i : Nat) (v w : Validator) (before : m.state.validators.data[i]? = some v)
    -- The key `i` is the validator `w` at `n`.
    (after : n.state.validators.data[i]? = some w)
    -- Before the step, the exit epoch of the key is the far future epoch.
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    -- After the step, the key has an exit epoch assigned.
    (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- At `x` the key is active and unslashed, with no exit epoch assigned.
    (reference : NewReference x i)
    -- Its effective balance drops somewhere along `pre`.
    (drop : FirstDown pre i) : i ∈ ledger.sourceFalling := by
  obtain ⟨initial, initialFound, initialUnset⟩ : ∃ u, x.state.validators.data[i]? = some u ∧
      u.exitEpoch = FAR_FUTURE_EPOCH := by
    unfold NewReference at reference
    cases h : x.state.validators.data[i]? with
    | none => simp [h] at reference
    | some u =>
      simp only [h, Option.any_some, Bool.and_eq_true, beq_iff_eq] at reference
      exact ⟨u, rfl, reference.2⟩
  obtain ⟨final, finalFound, finalLife⟩ :=
    (rest.registryLifecycle (supported.within.suffix
      (fork_le_of_chainSteps (pre.snoc step).chainSteps))).validators i w after
  have finalAssigned : final.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [finalLife.exitEpoch assigned]
    exact assigned
  -- Its stop holds a charge, since its exit goes from FAR at `x` to assigned at `y`.
  obtain ⟨c, chosen, _⟩ :=
    (ledger.stops i).charge_of_new_exit initialFound
      finalFound initialUnset finalAssigned
  have selected := (ledger.stops i).selected
  rw [chosen] at selected
  obtain ⟨_, _, _, next, assigning, remaining, split₂, _, v', w', atStop, atNext, unset',
    assigned', _⟩ := selected
  have caps := supported.2.2.1
  -- The key is unslashed at its stop state, since its exit is still FAR there.
  have clean : v'.slashed = false := by
    cases flag : v'.slashed
    · rfl
    · exact absurd unset' (run_slashed_exit_assigned (shared.append (ledger.stops i).pre)
        supported.1 caps delay i v' atStop flag)
  have split₁ := (pre.snoc_append_eq step rest).symm.trans split
  -- The stop's assigning step cannot lie inside `pre`, where the exit is still FAR at its end.
  --
  -- Nor can it be `pre` itself.
  --
  -- So `pre` is a prefix of the stop's run.
  have firstDown : FirstDown (ledger.stops i).pre i := by
    rcases Run.prefix_total pre _ ((ledger.stops i).pre.snoc assigning) remaining split₁ split₂
      with ⟨r, extended⟩ | ⟨r, inside⟩
    · rcases Run.prefix_snoc pre r (ledger.stops i).pre assigning extended with
        ⟨same, _⟩ | ⟨r', earlier⟩
      · subst same
        obtain rfl := Option.some.inj (before.symm.trans atNext)
        exact absurd unset assigned'
      · rw [← earlier]
        exact firstDown_append pre r' i drop
    · obtain ⟨later, laterFound, life⟩ := (r.registryLifecycle
        ((supported.within.suffix
          (fork_le_of_chainSteps ((ledger.stops i).pre.snoc assigning).chainSteps)).prefix
          (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps rest.chainSteps)))).validators
        i w' atNext
      obtain rfl := Option.some.inj (laterFound.symm.trans before)
      exact absurd ((life.exitEpoch assigned').symm.trans unset) assigned'
  refine (ledger.exactSourceCarrier i).mpr ⟨(Array.getElem?_eq_some_iff.mp initialFound).1,
    reference, ?_, firstDown⟩
  simp [atStop, clean]

/-- A key whose exit a step assigns, after a first drop, is a source-falling key. -/
theorem RoundLedger.sourceFalling_of_firstDown
    {g x y m n : ForkedBeaconState preset} {high : Nat} {tail : Run config checks x y}
    -- The branch `tail` has a round ledger, with the budgets read without Gloas.
    (ledger : RoundLedger tail high)
    -- A run from `g` reaches `x`.
    (shared : Run config checks g x)
    -- The branch is supported and ends before Gloas.
    (supported : Supported shared tail high)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The branch splits into a run `pre` to `m`, a step to `n` and a run `rest` to `y`.
    (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n y)
    -- The run `pre`, the step and the run `rest` in turn make up the branch `tail`.
    (split : (pre.snoc step).append rest = tail)
    -- The key `i` is the validator `v` at `m`.
    (i : Nat) (v w : Validator) (before : m.state.validators.data[i]? = some v)
    -- The key `i` is the validator `w` at `n`.
    (after : n.state.validators.data[i]? = some w)
    -- Before the step, the exit epoch of the key is the far future epoch.
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    -- After the step, the key has an exit epoch assigned.
    (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- At `x` the key is active and unslashed, with no exit epoch assigned.
    (reference : NewReference x i)
    -- Its effective balance drops somewhere along `pre`.
    (drop : FirstDown pre i) :
    -- The key is a source-falling key of the ledger.
    i ∈ ledger.sourceFalling :=
  RoundLedgerWith.sourceFalling_of_firstDown ledger shared supported.toWith delay pre step rest
    split i v w before after unset assigned reference drop

/-- This is the assignment premise of the reserved replay of one consolidation request.

It is the form after the approved weakening.

It covers only keys with exit FAR at `s` whose exit is assigned at `t`. -/
def RequestAssigned (rounding : Nat → Nat) {fork : Fork} (s t : BeaconState preset fork)
    (owned : Ownership) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch = FAR_FUTURE_EPOCH →
    (∃ w, t.validators.data[i]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH) →
    owned.original i ≤ v.effectiveBalance.toNat + rounding i

/-- The block assignment bound at a block input, from the carried bound and the rounding premise. -/
theorem blockAssigned_of_originalDown {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork} {m n : BeaconState preset fork}
    -- A run leads from `x` to the block input `m`.
    (pre : Run config checks x ⟨fork, m⟩)
    {epoch : Epoch} {suffix : List PendingConsolidation} {o : Ownership}
    -- The carried bound holds, so a key above its effective balance had a first drop.
    (down : OriginalDown pre o)
    -- The reserve cut holds at `m`, so a key with a positive original is a new reference key.
    (reserve : ReserveCut x high ⟨fork, m⟩ epoch suffix o)
    -- Take a key whose exit the block assigns, from the far future epoch at `m`.
    (roundingAt : ∀ (i : Nat) (v w : Validator), m.validators.data[i]? = some v →
      n.validators.data[i]? = some w →
      v.exitEpoch = FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH →
      -- If it is a new reference key with a first drop on the run, its rounding is one increment.
      NewReference x i → FirstDown pre i →
      rounding i = preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    -- A key the block sends to exit has an original at most its effective balance plus rounding.
    BlockAssigned rounding m n o := by
  intro i v w found later unset assigned
  have d := down i
  have effective : effectiveAt ⟨fork, m⟩ i = v.effectiveBalance.toNat := by
    simp [effectiveAt, found]
  rw [effective] at d
  by_cases small : o.original i ≤ v.effectiveBalance.toNat
  · omega
  · have ref : NewReference x i := by
      by_contra notReference
      have zero := (reserve.2.2.1 i).2 notReference
      omega
    by_cases f : FirstDown pre i
    · rw [roundingAt i v w found later unset assigned ref f]
      rw [ite_eq_left f] at d
      exact d
    · rw [ite_eq_right f] at d
      omega

/-- Inside a block from `m` to `n`, its assignment bound gives that of a request from `s` to `t`. -/
theorem requestAssigned_of_block {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork} {m s t n : BeaconState preset fork} {epoch : Epoch}
    {suffix : List PendingConsolidation} {ownedM owned : Ownership}
    -- The block assignment bound holds from `m` to `n` for the ownership `ownedM`.
    (block : BlockAssigned rounding m n ownedM)
    -- From `m` to `s` each validator keeps its index and its assigned epochs.
    (lifeMS : RegistryLifecycle m s)
    -- From `m` to `s` each validator keeps its effective balance.
    (kept : EffectiveKept m s)
    -- From `t` to `n` each validator keeps its index and its assigned epochs.
    (lifeTN : RegistryLifecycle t n)
    -- Each original of `owned` is at most that of `ownedM`.
    (lower : ∀ i, owned.original i ≤ ownedM.original i)
    -- The reserve cut holds at `s` for `owned`.
    (reserve : ReserveCut x high ⟨fork, s⟩ epoch suffix owned)
    -- The registry at `m` is at least as long as at `x`.
    (sizeX : x.state.validators.data.size ≤ m.validators.data.size) :
    -- A key the request sends to exit has an original at most its effective balance plus rounding.
    RequestAssigned rounding s t owned := by
  rintro i v found unset ⟨w, later, assigned⟩
  have l := lower i
  by_cases inside : i < m.validators.data.size
  · have uFound : m.validators.data[i]? = some m.validators.data[i] :=
      Array.getElem?_eq_getElem inside
    obtain ⟨v', vFound, uLife⟩ := lifeMS.validators i _ uFound
    obtain rfl := Option.some.inj (vFound.symm.trans found)
    have uUnset : m.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH := by
      by_contra set
      exact set ((uLife.exitEpoch set).symm.trans unset)
    have same := kept i inside
    simp only [effectiveAt, found, uFound, Option.map_some, Option.getD_some] at same
    obtain ⟨w', wFound, wLife⟩ := lifeTN.validators i w later
    have b := block i _ w' uFound wFound uUnset (by rw [wLife.exitEpoch assigned]; exact assigned)
    omega
  · have none : x.state.validators.data[i]? = none :=
      Array.getElem?_eq_none_iff.mpr (by omega)
    have zero := (reserve.2.2.1 i).1
    simp only [effectiveAt, none, Option.map_none, Option.getD_none] at zero
    omega

end

end EthLib.Consensus.DirectSafety.Apriori.Internal
