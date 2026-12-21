module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
public import EthLib.Consensus.Proofs.ForkChoice.HonestConfirmations

/-!
# Proofs: consecutive runs of an honest validator under the duty to run the rule

Under the duty, the runs of an honest validator over a range of slots come at consecutive slots.

Each run reads the rule store that the run before returned.

They form the calls, with their slots, that the theorems on confirmed calls take.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

section ConsecutiveRuns

variable {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {genesisTimeMs : UInt64}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {J : Set ValidatorIndex}
  {e : Execution (honestConfirming config checks sources genesisTimeMs anchorState anchorBlock
    assignment) J} {v : ValidatorIndex}

/-- An event changes the rule store and the last run of a validator only by a run of it. -/
private theorem confirming_step (n : ℕ) :
    ((e.world (n + 1)).state v).fcr = ((e.world n).state v).fcr ∧
      ((e.world (n + 1)).state v).lastSlot = ((e.world n).state v).lastSlot ∨
    ∃ slot fcr, ConfirmAt e v slot n fcr ∧ ((e.world (n + 1)).state v).fcr = fcr ∧
      ((e.world (n + 1)).state v).lastSlot = some slot := by
  have allowed := e.allowed_world n
  rw [Execution.world_succ]
  cases event : e.events n with
  | move u s =>
    rw [event] at allowed
    by_cases same : v = u
    · subst same
      obtain ⟨-, moved⟩ := allowed
      simp only [World.apply, Function.update_self]
      rcases moved.fcr_eq_or with kept | ⟨slot, start, fresh, genesis, upToDate, current, store,
        confirmed, last⟩
      · exact .inl kept
      · obtain ⟨_, fcr, _⟩ := s
        simp only at store last
        subst store last
        exact .inr ⟨slot, fcr, ⟨event, start, fresh, genesis, upToDate, current, confirmed⟩,
          rfl, rfl⟩
    · exact .inl (by simp [World.apply, Function.update_of_ne same])
  | _ => exact .inl ⟨rfl, rfl⟩

/-- After a run, the rule store is its result and the last run is its slot. -/
private theorem confirming_after_run {slot : Slot} {n : ℕ} {fcr : FastConfirmationStore}
    (run : ConfirmAt e v slot n fcr) :
    ((e.world (n + 1)).state v).fcr = fcr ∧
      ((e.world (n + 1)).state v).lastSlot = some slot := by
  rw [Execution.world_succ, run.moves]
  simp [World.apply]

/-- The slot of the last run only grows along the execution. -/
private theorem confirming_lastSlot_mono {n n' : ℕ} (le : n ≤ n') {a : Slot}
    (atN : ((e.world n).state v).lastSlot = some a) :
    ∃ b, ((e.world n').state v).lastSlot = some b ∧ a ≤ b := by
  induction n', le using Nat.le_induction with
  | base => exact ⟨a, atN, UInt64.le_refl a⟩
  | succ m _ ih =>
    obtain ⟨b, hb, ab⟩ := ih
    rcases confirming_step (e := e) (v := v) m with ⟨-, same⟩ | ⟨slot, fcr, run, -, last⟩
    · exact ⟨b, same.trans hb, ab⟩
    · exact ⟨slot, last, UInt64.le_trans ab (UInt64.le_of_lt (run.fresh b hb))⟩

/-- With no run between two events, the rule store and last run stay unchanged. -/
private theorem confirming_frame {p q : ℕ} (le : p ≤ q)
    (noRun : ∀ j slot fcr, p ≤ j → j < q → ¬ ConfirmAt e v slot j fcr) :
    ((e.world q).state v).fcr = ((e.world p).state v).fcr ∧
      ((e.world q).state v).lastSlot = ((e.world p).state v).lastSlot := by
  induction q, le using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ m pm ih =>
    obtain ⟨f, l⟩ := ih fun j slot fcr pj jm => noRun j slot fcr pj (by omega)
    rcases confirming_step (e := e) (v := v) m with ⟨f', l'⟩ | ⟨slot, fcr, run, -, -⟩
    · exact ⟨f'.trans f, l'.trans l⟩
    · exact absurd run (noRun m slot fcr pm (by omega))

/-- The run of an earlier slot is an earlier event. -/
private theorem confirming_order {a b : Slot} {m n : ℕ} {f g : FastConfirmationStore}
    (runA : ConfirmAt e v a m f) (runB : ConfirmAt e v b n g) (slotLt : a < b) : m < n := by
  by_contra! nm
  rcases Nat.lt_or_eq_of_le nm with nm | rfl
  · obtain ⟨c, hc, bc⟩ := confirming_lastSlot_mono (Nat.succ_le_of_lt nm)
      (confirming_after_run runB).2
    exact absurd (UInt64.lt_trans (UInt64.lt_of_le_of_lt bc (runA.fresh c hc)) slotLt)
      (UInt64.lt_irrefl _)
  · have := runA.moves.symm.trans runB.moves
    simp only [Event.move.injEq, ConfirmingState.mk.injEq, Option.some.injEq] at this
    exact absurd (this.2.2.2 ▸ slotLt) (UInt64.lt_irrefl _)

/-- A run between two runs has a slot strictly between their slots. -/
private theorem confirming_between {a b c : Slot} {m j n : ℕ} {f g h : FastConfirmationStore}
    (runA : ConfirmAt e v a m f) (runC : ConfirmAt e v c j h) (runB : ConfirmAt e v b n g)
    (mj : m < j) (jn : j < n) : a < c ∧ c < b := by
  obtain ⟨d, hd, ad⟩ := confirming_lastSlot_mono (Nat.succ_le_of_lt mj)
    (confirming_after_run runA).2
  obtain ⟨d', hd', cd⟩ := confirming_lastSlot_mono (Nat.succ_le_of_lt jn)
    (confirming_after_run runC).2
  exact ⟨UInt64.lt_of_le_of_lt ad (runC.fresh d hd),
    UInt64.lt_of_le_of_lt cd (runB.fresh d' hd')⟩

/-- An event is the run of at most one slot, with one result. -/
private theorem confirming_unique {a b : Slot} {n : ℕ} {f g : FastConfirmationStore}
    (runA : ConfirmAt e v a n f) (runB : ConfirmAt e v b n g) : a = b ∧ f = g := by
  have := runA.moves.symm.trans runB.moves
  simp only [Event.move.injEq, ConfirmingState.mk.injEq, Option.some.injEq] at this
  exact ⟨this.2.2.2, this.2.2.1⟩

/-- Under the duty, the runs of an honest validator form consecutive calls from the first slot.

The range starts at the first slot that starts in the execution, so no run comes before it.

Each run reads the rule store that the run before returned.

It records the head of the run before as its previous head. -/
theorem Confirms.calls_of_range
    -- The slot set, stabilisation time and confirming duty on the execution.
    {slots : Set Slot} {stable : ℕ} (duty : Confirms slots stable e)
    -- The validator is honest.
    (honest : v ∈ J)
    -- The validator starts with no run and the rule store of its store's finalized checkpoint.
    (initial : (e.start v).Initial)
    -- The last slot is `k` slots after the first slot.
    {firstSlot lastSlot : Slot} {k : ℕ} (lastNat : lastSlot.toNat = firstSlot.toNat + k)
    -- Every slot in the range belongs to the duty's slot set.
    (covered : ∀ slot : Slot, firstSlot ≤ slot → slot ≤ lastSlot → slot ∈ slots)
    {begin finish : UInt64}
    -- The start time of the first slot fits in 64 bits.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs firstSlot = .ok begin)
    -- The first slot starts at or after the start of the execution and `stable`.
    (started : e.startTime ≤ begin.toNat) (stabilised : stable ≤ begin.toNat)
    -- The start time of the last slot fits in 64 bits.
    (finishOk : computeTimeAtSlotMs config genesisTimeMs lastSlot = .ok finish)
    -- Every earlier slot starts before the execution, so the validator cannot run the rule there.
    (early : ∀ slot < firstSlot, ∀ time, IsSlotStart config genesisTimeMs slot time →
      time < e.startTime) :
    -- One event per slot of the range, in increasing order, and the optimistic store of each run.
    ∃ (events : List ℕ) (optimistic : ℕ → OptimisticStore preset fork),
      events.length = k + 1 ∧ events.Pairwise (· < ·) ∧
      -- The `i`-th event is the duty's run at slot `firstSlot + i`.
      ∀ i n, events[i]? = some n → ∃ slot after, slot.toNat = firstSlot.toNat + i ∧
        ConfirmAt e v slot n after ∧
        -- It is the `i`-th call of a run of calls from the start's rule store.
        CallAt (e := e.toForkChoice) v optimistic events
          (getFastConfirmationStore (e.start v).store) i n ((e.world n).state v).fcr after ∧
        -- The store is up to date at the call.
        UpToDate config checks sources (e.toForkChoice.world n).time
          ((e.toForkChoice.world n).view v) ((e.toForkChoice.world n).state v) ∧
        -- The clock of the store is in the slot, and the call is at the start of that slot.
        (∃ start, ((e.toForkChoice.world n).state v).getCurrentSlot config = .ok slot ∧
          computeTimeAtSlotMs config genesisTimeMs slot = .ok start ∧
          (e.toForkChoice.world n).time = start.toNat) ∧
        -- The run finds the run of the slot before as its last run, and reads its returned store.
        ∀ j m, i = j + 1 → events[j]? = some m → ∀ prev before, ConfirmAt e v prev m before →
          ((e.world n).state v).lastSlot = some prev ∧ ((e.world n).state v).fcr = before ∧
          -- Its previous head is the head of the run before.
          (∃ head, ((e.world m).state v).store.getHead config fork = .ok head ∧
            before.currentSlotHead = head.root ∧ after.previousSlotHead = head.root) ∧
          -- Suppose an epoch has more than one slot, and the slot is the first of an epoch.
          --
          -- The run then observes the unrealized justified checkpoint of the run before's store.
          (1 < preset.SLOTS_PER_EPOCH → isStartSlotAtEpoch preset slot = .ok true →
            after.currentEpochObservedJustifiedCheckpoint =
              ((e.world m).state v).store.unrealizedJustifiedCheckpoint) ∧
          -- Outside an epoch's first slot, its observed checkpoint stays unchanged.
          (isStartSlotAtEpoch preset slot = .ok false →
            after.currentEpochObservedJustifiedCheckpoint =
              before.currentEpochObservedJustifiedCheckpoint) := by
  have fits : ∀ i ≤ k, firstSlot.toNat + i < 2 ^ 64 := fun i hi => by
    have := lastSlot.toNat_lt
    omega
  let slotOf : ℕ → Slot := fun i => UInt64.ofNat (firstSlot.toNat + i)
  have slotNat : ∀ i ≤ k, (slotOf i).toNat = firstSlot.toNat + i := fun i hi => by
    have := fits i hi
    simp only [slotOf, UInt64.toNat_ofNat']
    omega
  have lowI : ∀ i ≤ k, firstSlot ≤ slotOf i := fun i hi =>
    UInt64.le_iff_toNat_le.mpr (by rw [slotNat i hi]; omega)
  have highI : ∀ i ≤ k, slotOf i ≤ lastSlot := fun i hi =>
    UInt64.le_iff_toNat_le.mpr (by rw [slotNat i hi]; omega)
  -- Each slot of the range has a start time, no earlier than that of the first slot.
  have startOf : ∀ i ≤ k, ∃ start,
      computeTimeAtSlotMs config genesisTimeMs (slotOf i) = .ok start ∧
        begin.toNat ≤ start.toNat := by
    intro i hi
    obtain ⟨start, startOk, -, -⟩ := exists_timeAtSlotMs_of_le (highI i hi) finishOk
    obtain ⟨b', bOk, -, le⟩ := exists_timeAtSlotMs_of_le (lowI i hi) startOk
    rw [beginOk, Except.ok.injEq] at bOk
    subst bOk
    exact ⟨start, startOk, UInt64.le_iff_toNat_le.mp le⟩
  -- So the duty gives a run at each slot of the range.
  have runs : ∀ i, ∃ n fcr, i ≤ k → ConfirmAt e v (slotOf i) n fcr := by
    intro i
    by_cases hi : i ≤ k
    · obtain ⟨start, startOk, le⟩ := startOf i hi
      obtain ⟨n, fcr, r⟩ := duty v honest (slotOf i) (covered _ (lowI i hi) (highI i hi))
        start.toNat ⟨start, startOk, rfl⟩ (by omega) (by omega)
      exact ⟨n, fcr, fun _ => r⟩
    · exact ⟨0, (e.start v).fcr, fun h => absurd h hi⟩
  choose eventOf resultOf run using runs
  have nonempty : Nonempty (OptimisticStore preset fork) :=
    let ⟨o, _⟩ := (run 0 (Nat.zero_le _)).confirmed
    ⟨o⟩
  -- The optimistic store of each run, chosen once per event.
  let opt : ℕ → OptimisticStore preset fork := fun n => Classical.epsilon fun o =>
    ∀ slot fcr, ConfirmAt e v slot n fcr →
      ((e.world n).state v).store.onFastConfirmation config o ((e.world n).state v).fcr = .ok fcr
  have optOk : ∀ {slot n fcr}, ConfirmAt e v slot n fcr →
      ((e.world n).state v).store.onFastConfirmation config (opt n) ((e.world n).state v).fcr =
        .ok fcr := by
    intro slot n fcr r
    obtain ⟨o, ok⟩ := r.confirmed
    exact Classical.epsilon_spec (p := fun o => ∀ slot fcr, ConfirmAt e v slot n fcr →
      ((e.world n).state v).store.onFastConfirmation config o ((e.world n).state v).fcr = .ok fcr)
      ⟨o, fun slot' fcr' r' => (confirming_unique r r').2 ▸ ok⟩ slot fcr r
  -- The runs come in the order of their slots, with no run between two consecutive ones.
  have ordered : ∀ i j, i ≤ k → j ≤ k → i < j → eventOf i < eventOf j := fun i j hi hj ij =>
    confirming_order (run i hi) (run j hj)
      (UInt64.lt_iff_toNat_lt.mpr (by rw [slotNat i hi, slotNat j hj]; omega))
  have gap : ∀ i, i < k → ∀ j slot fcr, eventOf i + 1 ≤ j → j < eventOf (i + 1) →
      ¬ ConfirmAt e v slot j fcr := by
    intro i hi j slot fcr lo up r
    obtain ⟨a, b⟩ := confirming_between (run i (by omega)) r (run (i + 1) hi) (by omega) up
    have a' := UInt64.lt_iff_toNat_lt.mp a
    have b' := UInt64.lt_iff_toNat_lt.mp b
    rw [slotNat i (by omega)] at a'
    rw [slotNat (i + 1) hi] at b'
    omega
  have s0 : slotOf 0 = firstSlot :=
    UInt64.toNat_inj.mp (by rw [slotNat 0 (Nat.zero_le _)]; rfl)
  -- No run comes before the first one: its slot would start before the execution.
  have before0 : ∀ j slot fcr, 0 ≤ j → j < eventOf 0 → ¬ ConfirmAt e v slot j fcr := by
    intro j slot fcr _ jn r
    have time : (e.world 0).time ≤ (e.world j).time := e.monotone_time (Nat.zero_le j)
    obtain ⟨d, hd, cd⟩ := confirming_lastSlot_mono (Nat.succ_le_of_lt jn)
      (confirming_after_run r).2
    have dl := (run 0 (Nat.zero_le _)).fresh d hd
    rw [s0] at dl
    exact absurd (early slot (UInt64.lt_of_le_of_lt cd dl) _ r.atTime) (Nat.not_lt.mpr time)
  have fcr0 : ((e.world (eventOf 0)).state v).fcr = getFastConfirmationStore (e.start v).store :=
    (confirming_frame (Nat.zero_le _) before0).1.trans initial.1
  have fcrSucc : ∀ i, i < k → ((e.world (eventOf (i + 1))).state v).fcr = resultOf i ∧
      ((e.world (eventOf (i + 1))).state v).lastSlot = some (slotOf i) := by
    intro i hi
    obtain ⟨f, l⟩ :=
      confirming_frame (Nat.succ_le_of_lt (ordered i (i + 1) (by omega) hi (by omega))) (gap i hi)
    rw [f, l]
    exact confirming_after_run (run i (by omega))
  have inner : ∀ m, (e.toForkChoice.world m).state v = ((e.world m).state v).store := fun m => by
    rw [e.toForkChoice_world]
    rfl
  -- The rule store at each run is the fold of the runs before it, from the start's store.
  have fold : ∀ i ≤ k, (((List.range i).map eventOf).map fun m =>
      ((e.toForkChoice.world m).state v, opt m)).foldlM
      (fun fcr call => call.1.onFastConfirmation config call.2 fcr)
      (getFastConfirmationStore (e.start v).store) = .ok ((e.world (eventOf i)).state v).fcr := by
    intro i
    induction i with
    | zero => intro _; simp [fcr0, pure, Except.pure]
    | succ i ih =>
      intro hi
      rw [List.range_succ, List.map_append, List.map_append, List.foldlM_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, inner]
      rw [bind_ok_iff]
      refine ⟨_, rfl, ?_⟩
      rw [bind_ok_iff]
      exact ⟨_, optOk (run i (by omega)), by rw [(fcrSucc i hi).1]; rfl⟩
  have idx : ∀ i n, ((List.range (k + 1)).map eventOf)[i]? = some n → i ≤ k ∧ eventOf i = n := by
    intro i n h
    obtain ⟨len, eq⟩ := List.getElem?_eq_some_iff.mp h
    simp only [List.length_map, List.length_range] at len
    simp only [List.getElem_map, List.getElem_range] at eq
    exact ⟨by omega, eq⟩
  refine ⟨(List.range (k + 1)).map eventOf, opt, by simp, ?_, ?_⟩
  · exact List.pairwise_map.mpr ((List.pairwise_lt_range).imp_of_mem fun {a b} ha hb ab =>
      ordered a b (by simp at ha; omega) (by simp at hb; omega) ab)
  intro i n h
  obtain ⟨hi, rfl⟩ := idx i n h
  have take : ((List.range (k + 1)).map eventOf).take i = (List.range i).map eventOf := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  obtain ⟨st, stOk, tEq⟩ := (run i hi).atTime
  refine ⟨slotOf i, resultOf i, slotNat i hi, run i hi, ⟨h, by rw [take]; exact fold i hi,
    by rw [inner]; exact optOk (run i hi)⟩, ?_,
    ⟨st, by rw [inner]; exact (run i hi).current, stOk, by rw [e.toForkChoice_world]; exact tEq⟩,
    ?_⟩
  · rw [e.toForkChoice_world]
    exact (run i hi).upToDate
  -- Two consecutive runs: the second reads the first one's result and slot.
  intro j m ij hm prev before r
  subst ij
  obtain ⟨hj, rfl⟩ := idx j m hm
  obtain ⟨rfl, rfl⟩ := confirming_unique r (run j hj)
  obtain ⟨f, l⟩ := fcrSucc j (by omega)
  obtain ⟨hdM, hdMOk, headsM⟩ := Store.onFastConfirmation_heads (optOk (run j hj))
  obtain ⟨hdN, -, headsN⟩ := Store.onFastConfirmation_heads (optOk (run (j + 1) hi))
  simp only [Prod.mk.injEq] at headsM headsN
  obtain ⟨sN, sNOk, -, -, -, notStart⟩ :=
    Store.onFastConfirmation_checkpoints (optOk (run (j + 1) hi))
  obtain rfl : slotOf (j + 1) = sN := Except.ok.inj ((run (j + 1) hi).current.symm.trans sNOk)
  refine ⟨l, f, ⟨hdM, hdMOk, headsM.2, by rw [headsN.1, f, headsM.2]⟩, fun long st => ?_,
    fun st => ?_⟩
  · -- At an epoch's first slot the run observes the unrealized checkpoint of the run before.
    have stepOk : Uint64.addChecked (slotOf j) 1 = .ok (slotOf (j + 1)) :=
      Uint64.addChecked_ok_iff.mpr ⟨by
        simp only [UInt64.toNat_one]
        rw [slotNat j hj]
        have := fits (j + 1) hi
        omega, by simp only [UInt64.toNat_one]; rw [slotNat j hj, slotNat (j + 1) hi]; omega⟩
    exact ConfirmedCalls.observed_eq_unrealized_of_epoch_start long (optOk (run j hj))
      (run j hj).current (by rw [← f]; exact optOk (run (j + 1) hi)) (run (j + 1) hi).current
      stepOk st
  · rw [(notStart st).1, f]

end ConsecutiveRuns

end EthLib.Consensus.Models.Network
