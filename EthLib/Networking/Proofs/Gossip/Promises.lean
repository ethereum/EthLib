module

public import EthLib.Networking.Proofs.Gossip.Scoring
import EthLib.Networking.Proofs.Gossip.Membership

/-!
# IWANT promise and behaviour-penalty accounting in the scored router

A trace of scored-router calls and reconnect gaps updates pending IWANT promises from the log.

The same fold over the emitted log determines each peer's behaviour penalty across the trace.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Promises

open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Scoring
open EthLib.Networking.Proofs.Gossip.Membership

/-- A timestamped scored-router call: `none` is a heartbeat; `some` is RPC, publish, join/leave. -/
abbrev PromiseAction := Nat × Option ((PeerId × Rpc) ⊕ Message ⊕ (String × Bool))

/-- A disconnect-and-reconnect gap `(peer, ip, disconnectTime, reconnectTime)`. -/
abbrev PromiseGap := PeerId × ByteArray × Nat × Nat

/-- One interval of router calls followed by an optional disconnect-and-reconnect gap. -/
abbrev PromiseInterval := List PromiseAction × Option PromiseGap

/-- One logged step: `(timestamp, isHeartbeat, output)`. -/
abbrev PromiseLogRow := Nat × Bool × RouterOutput

/-- One logged interval: step rows followed by its optional disconnect-and-reconnect gap. -/
abbrev PromiseReport := List PromiseLogRow × Option PromiseGap

/-- Whether a score event is a first delivery matching the message ID of a pending promise. -/
def isPromiseDelivery (event : ScoreEvent) (debt : PeerId × MessageId × Nat) : Bool :=
  match event with
  | .firstDelivery _ id _ => debt.2.1 == id
  | _ => false

/-- Whether a peer score event immediately adds one to that peer's behaviour penalty. -/
def isImmediatePenalty (event : PeerId × ScoreEvent) (peer : PeerId) : Bool :=
  (event.1 == peer) &&
    match event.2 with
    | .graftInBackoff _ | .extensionsAfterFirst | .unrequestedPartial => true
    | _ => false

/-- Whether a logged step is a heartbeat past the promise deadline. -/
def isPromiseExpired (row : PromiseLogRow) (debt : PeerId × MessageId × Nat) : Bool :=
  row.2.1 && debt.2.2.blt row.1

/-- First settling outcome of a promise across a suffix of logged steps.

`some true` means fulfilled, `some false` means broken at a late heartbeat, and `none` pending. -/
def promiseStatus (debt : PeerId × MessageId × Nat) (rows : List PromiseLogRow) : Option Bool :=
  rows.findSome? fun row =>
    if row.2.2.events.any fun e => isPromiseDelivery e.2 debt then
      some true
    else if isPromiseExpired row debt then
      some false
    else
      none

/-- Promises opened by IWANT control messages emitted at one logged step. -/
def openedPromises (c : ScoringChoices) (pick : PromisePick) (row : PromiseLogRow) :
    List (PeerId × MessageId × Nat) :=
  row.2.2.control.flatMap fun send =>
    send.2.iwant.filterMap fun w =>
      (pick (w.messageIds.filterMap MessageId.ofBytes?)).map fun id =>
        (send.1, id, row.1 + c.iwantFollowupMs)

/-- Tag every newly opened promise in a list of rows with the strict suffix after its creation. -/
def taggedOpenedPromises (c : ScoringChoices) (pick : PromisePick) :
    List PromiseLogRow → List ((PeerId × MessageId × Nat) × List PromiseLogRow)
  | [] => []
  | row :: rows =>
    (openedPromises c pick row).map (fun d => (d, rows)) ++ taggedOpenedPromises c pick rows

/-- Pure fold step updating pending promises and one peer's behaviour penalty for one report. -/
def trackPromiseReport (c : ScoringChoices) (pick : PromisePick) (peer : PeerId)
    (state : List (PeerId × MessageId × Nat) × Rat) (report : PromiseReport) :
    List (PeerId × MessageId × Nat) × Rat :=
  let occurrences :=
    state.1.map (fun d => (d, report.1)) ++ taggedOpenedPromises c pick report.1
  let openDebts := (occurrences.filter fun o => (promiseStatus o.1 o.2).isNone).map Prod.fst
  let late :=
    (occurrences.filter fun o => o.1.1 == peer && promiseStatus o.1 o.2 == some false).length
  let immediate :=
    ((report.1.flatMap fun r => r.2.2.events).filter fun e => isImmediatePenalty e peer).length
  let total := state.2 + ((immediate + late : Nat) : Rat)
  let penalty := report.2.elim total fun g =>
    cond (peer == g.1 && (g.2.2.1 + c.retainScoreMs).ble g.2.2.2) 0 total
  (openDebts, penalty)

/-- Execute one scored-router action. -/
def applyPromiseAction (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (sel : Select) (backoffMs pruneBackoffMs : Nat)
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    (action : PromiseAction) (router : ScoredRouter) : ScoredRouter × RouterOutput :=
  action.2.elim (router.heartbeat p cc c pick sel action.1) (Sum.elim
    (fun x => router.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate
      action.1 x.1 x.2)
    (Sum.elim (fun m => router.publish p cc c sel msgId action.1 m)
      (fun x => cond x.2 (router.join p c pick sel action.1 x.1)
        (router.leave cc c pick action.1 x.1))))

/-- Execute a list of scored-router actions, collecting their logged rows. -/
def runPromiseActions (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (sel : Select) (backoffMs pruneBackoffMs : Nat)
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    (actions : List PromiseAction) : ScoredRouter → ScoredRouter × List PromiseLogRow :=
  actions.foldr (fun a tail z =>
    let v := applyPromiseAction p cc c pick sel backoffMs pruneBackoffMs msgId validate a z
    let t := tail v.1
    (t.1, (a.1, a.2.isNone, v.2) :: t.2)) (fun z => (z, []))

/-- Execute a trace of intervals, applying each optional disconnect-and-reconnect gap. -/
def runPromiseIntervals (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (sel : Select) (backoffMs pruneBackoffMs : Nat)
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    (intervals : List PromiseInterval) : ScoredRouter → ScoredRouter × List PromiseReport :=
  intervals.foldr (fun i tail z =>
    let a := runPromiseActions p cc c pick sel backoffMs pruneBackoffMs msgId validate i.1 z
    let next := i.2.elim a.1 fun g =>
      (a.1.disconnect c pick g.2.2.1 g.1).1.connect g.2.2.2 g.1 g.2.1
    let b := tail next
    (b.1, (a.2, i.2) :: b.2)) (fun z => (z, []))

section Helpers

private abbrev Debt := PeerId × MessageId × Nat
private abbrev Event := PeerId × ScoreEvent
private abbrev Tagged := Debt × List PromiseLogRow

/-- Behaviour penalty counter of one peer in a score state. -/
private def p7 (s : ScoreState) (q : PeerId) : Rat :=
  (s.entry q).counters.behaviourPenalty

/-- Applying one score event filters promises by matching first-delivery message IDs. -/
private theorem event_promises (p : ScoreParams) (t : Nat) (s : ScoreState) (e : Event) :
    (s.apply p t e).promises = s.promises.filter fun d => !(isPromiseDelivery e.2 d) := by
  obtain ⟨q, e⟩ := e
  cases e with
  | firstDelivery a id r => cases r <;> rfl
  | partialDelivery a r =>
    cases r <;> exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | duplicate a id =>
    refine Eq.trans (b := s.promises) ?_ (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
    cases hd : s.deliveries.lookup id with
    | none => simp only [ScoreState.apply, hd]
    | some d =>
      cases h : s.nearFirst p t q a d <;> simp only [ScoreState.apply, hd, h, ↓reduceIte] <;>
        rfl
  | _ => exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm

/-- Applying one score event adds one to the behaviour penalty exactly for immediate penalties. -/
private theorem event_charge (p : ScoreParams) (t : Nat) (s : ScoreState) (e : Event)
    (q : PeerId) :
    p7 (s.apply p t e) q = p7 s q + cond (isImmediatePenalty e q) 1 0 := by
  obtain ⟨a, e⟩ := e
  unfold p7
  by_cases h : q = a
  · subst a
    simp only [isImmediatePenalty, beq_self_eq_true, Bool.true_and]
    cases e with
    | graft a => rw [apply_graft]; exact (add_zero _).symm
    | prune a =>
      simp only [ScoreState.apply, entry_modify, ↓reduceIte]
      exact (add_zero _).symm
    | firstDelivery a id r =>
      cases r <;> simp only [ScoreState.apply, entry_modify, ↓reduceIte] <;>
        exact (add_zero _).symm
    | duplicate a id =>
      simp only [Bool.cond_false, add_zero]
      cases hd : s.deliveries.lookup id with
      | none => simp only [ScoreState.apply, hd]
      | some d =>
        cases hn : s.nearFirst p t q a d <;>
          simp only [ScoreState.apply, hd, hn, ↓reduceIte, entry_modify] <;> rfl
    | graftInBackoff a => rw [apply_graftInBackoff]; rfl
    | extensionsAfterFirst => rw [apply_extensionsAfterFirst]; rfl
    | unrequestedPartial => rw [apply_unrequestedPartial]; rfl
    | partialDelivery a r =>
      cases r <;> simp only [ScoreState.apply, entry_modify, ↓reduceIte] <;>
        exact (add_zero _).symm
  · rw [apply_entry_ne _ _ _ _ _ h]
    simp only [isImmediatePenalty, beq_false_of_ne (Ne.symm h), Bool.false_and,
      Bool.cond_false, add_zero]

/-- Whether no event in the list fulfils the promise. -/
private def unfilled (es : List Event) (d : Debt) : Bool :=
  !(es.any fun e => isPromiseDelivery e.2 d)

/-- Folding a list of score events filters pending promises and counts immediate penalties. -/
private theorem all_events (p : ScoreParams) (t : Nat) (es : List Event) (s : ScoreState)
    (q : PeerId) :
    let u := es.foldl (fun st e => st.apply p t e) s
    u.promises = s.promises.filter (unfilled es) ∧
      p7 u q = p7 s q + ((es.filter fun e => isImmediatePenalty e q).length : Rat) := by
  induction es generalizing s with
  | nil =>
    refine ⟨(List.filter_eq_self.mpr ?_).symm, by simp⟩
    exact fun _ _ => rfl
  | cons e es ih =>
    have ⟨debts, charge⟩ := ih (s.apply p t e)
    simp only [List.foldl_cons]
    constructor
    · rw [debts, event_promises, List.filter_filter]
      apply congrArg (fun f => s.promises.filter f)
      funext d
      simp only [unfilled, List.any_cons, Bool.not_or, Bool.and_comm]
    · rw [charge, event_charge, List.filter_cons]
      cases isImmediatePenalty e q <;> simp [add_assoc, add_comm (1 : Rat)]

/-- Pending promises surviving one logged step. -/
private def waiting (r : PromiseLogRow) (ds : List Debt) : List Debt :=
  (ds.filter (unfilled r.2.2.events)).filter fun d => !(isPromiseExpired r d)

/-- Number of overdue promises of a peer broken at one logged step. -/
private def losses (r : PromiseLogRow) (ds : List Debt) (q : PeerId) : Nat :=
  ((ds.filter (unfilled r.2.2.events)).filter fun d => d.1 == q && isPromiseExpired r d).length

/-- Number of immediate penalty events for a peer at one logged step. -/
private def strikes (r : PromiseLogRow) (q : PeerId) : Nat :=
  (r.2.2.events.filter fun e => isImmediatePenalty e q).length

/-- Score-state update corresponding to one logged row. -/
private def updateScore (c : ScoringChoices) (pick : PromisePick) (r : PromiseLogRow)
    (s : ScoreState) : ScoreState :=
  let a := s.afterStep c pick r.1 r.2.2
  cond r.2.1 (a.breakPromises r.1) a

/-- Applying behaviour penalties preserves the promises list. -/
private theorem penalty_promises (ds : List Debt) (s : ScoreState) :
    (ds.foldl (fun st e => st.modify e.1 (·.penalize)) s).promises = s.promises := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (s.modify d.1 (·.penalize))

/-- A newly opened promise cannot already be past its deadline at the step that opened it. -/
private theorem fresh_not_expired (c : ScoringChoices) (pick : PromisePick) (r : PromiseLogRow)
    (d : Debt) (hd : d ∈ openedPromises c pick r) : d.2.2.blt r.1 = false := by
  obtain ⟨send, _, hs⟩ := List.mem_flatMap.mp hd
  obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp hs
  obtain ⟨id, _, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [Bool.eq_false_iff]
  intro h
  rw [Nat.blt_eq] at h
  exact Nat.not_lt.mpr (Nat.le_add_right _ _) h

/-- One logged step updates promises and behaviour penalty by waiting, opened, strikes, losses. -/
private theorem score_step (c : ScoringChoices) (pick : PromisePick) (r : PromiseLogRow)
    (s : ScoreState) (q : PeerId) :
    (updateScore c pick r s).promises = waiting r s.promises ++ openedPromises c pick r ∧
    p7 (updateScore c pick r s) q =
      p7 s q + ((strikes r q + losses r s.promises q : Nat) : Rat) := by
  let a := s.afterStep c pick r.1 r.2.2
  have ⟨hs, hp⟩ := all_events c.scoreParams r.1 r.2.2.events s q
  have before : a.promises = s.promises.filter (unfilled r.2.2.events) ++ openedPromises c pick r :=
    congrArg (· ++ openedPromises c pick r) hs
  have base : p7 a q = p7 s q + (strikes r q : Rat) := hp
  change (cond r.2.1 (a.breakPromises r.1) a).promises = _ ∧
    p7 (cond r.2.1 (a.breakPromises r.1) a) q = _
  cases h : r.2.1 with
  | false =>
    simp [waiting, isPromiseExpired, losses, h, before, base]
  | true =>
    have kept : ((openedPromises c pick r).filter fun d => !d.2.2.blt r.1) =
        openedPromises c pick r :=
      List.filter_eq_self.mpr fun d hd => by rw [fresh_not_expired c pick r d hd]; rfl
    have none : ((openedPromises c pick r).filter fun d => d.1 == q && d.2.2.blt r.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro d hd
      simp [fresh_not_expired c pick r d hd]
    simp only [Bool.cond_true, waiting, isPromiseExpired, losses, h, Bool.true_and]
    constructor
    · unfold ScoreState.breakPromises
      rw [penalty_promises]
      change (a.promises.filter fun d => !d.2.2.blt r.1) = _
      rw [before, List.filter_append, kept]
    · unfold p7
      rw [breakPromises_count]
      change p7 a q + (((a.promises.filter fun d =>
        d.1 == q && d.2.2.blt r.1).length : Nat) : Rat) = _
      rw [before, List.filter_append, none, List.append_nil, base, Nat.cast_add, add_assoc]
      rfl

/-- Still-pending promises among a list of tagged occurrences. -/
private def pendingTagged (os : List Tagged) : List Debt :=
  (os.filter fun o => (promiseStatus o.1 o.2).isNone).map Prod.fst

/-- Count of broken promises for a peer among a list of tagged occurrences. -/
private def brokenTagged (os : List Tagged) (q : PeerId) : Nat :=
  (os.filter fun o => o.1.1 == q && promiseStatus o.1 o.2 == some false).length

/-- Attach a common suffix of rows to every promise in a list. -/
private def attachRows (ds : List Debt) (rs : List PromiseLogRow) : List Tagged :=
  ds.map fun d => (d, rs)

/-- Pending promises distribute over list append. -/
private theorem pendingTagged_append (xs ys : List Tagged) :
    pendingTagged (xs ++ ys) = pendingTagged xs ++ pendingTagged ys := by
  unfold pendingTagged
  rw [List.filter_append, List.map_append]

/-- Broken promise counts add over list append. -/
private theorem brokenTagged_append (xs ys : List Tagged) (q : PeerId) :
    brokenTagged (xs ++ ys) q = brokenTagged xs q + brokenTagged ys q := by
  unfold brokenTagged
  rw [List.filter_append, List.length_append]

/-- One-step recurrence for `promiseStatus`. -/
private theorem promiseStatus_cons (r : PromiseLogRow) (rs : List PromiseLogRow) (d : Debt) :
    promiseStatus d (r :: rs) =
      cond (unfilled r.2.2.events d)
        (cond (isPromiseExpired r d) (some false) (promiseStatus d rs))
        (some true) := by
  simp only [promiseStatus, List.findSome?_cons, unfilled]
  cases h : r.2.2.events.any (fun e => isPromiseDelivery e.2 d) with
  | true => simp
  | false =>
    cases isPromiseExpired r d <;> simp

/-- Advancing an initial batch of promises by one row peels off its immediate losses. -/
private theorem initial_batch (ds : List Debt) (r : PromiseLogRow) (rs : List PromiseLogRow)
    (q : PeerId) :
    pendingTagged (attachRows ds (r :: rs)) = pendingTagged (attachRows (waiting r ds) rs) ∧
      brokenTagged (attachRows ds (r :: rs)) q =
        losses r ds q + brokenTagged (attachRows (waiting r ds) rs) q := by
  induction ds with
  | nil => simp [pendingTagged, brokenTagged, waiting, losses, attachRows]
  | cons d ds ih =>
    have ⟨hl, hb⟩ := ih
    unfold attachRows waiting pendingTagged at hl
    unfold attachRows waiting losses brokenTagged at hb
    unfold attachRows waiting pendingTagged losses brokenTagged
    simp only [List.map_cons, List.filter_cons, promiseStatus_cons]
    cases hf : unfilled r.2.2.events d <;> cases hex : isPromiseExpired r d <;>
      cases he : d.1 == q <;>
      simp [hl, hb, hex, he, List.filter_cons, Nat.add_right_comm]
    all_goals split <;> simp [hl] <;> split <;> simp [hb, Nat.add_assoc]

/-- All promise occurrences (initial plus newly opened) for an interval of rows. -/
private def intervalBook (c : ScoringChoices) (pick : PromisePick)
    (ds : List Debt) (rs : List PromiseLogRow) : List Tagged :=
  attachRows ds rs ++ taggedOpenedPromises c pick rs

/-- Total immediate penalty events for a peer across a list of logged rows. -/
private def totalStrikes (rs : List PromiseLogRow) (q : PeerId) : Nat :=
  ((rs.flatMap fun r => r.2.2.events).filter fun e => isImmediatePenalty e q).length

/-- Shifting an interval book by one row advances the initial batch and merges opened promises. -/
private theorem book_shift (c : ScoringChoices) (pick : PromisePick)
    (ds : List Debt) (r : PromiseLogRow) (rs : List PromiseLogRow) (q : PeerId) :
    let next := waiting r ds ++ openedPromises c pick r
    pendingTagged (intervalBook c pick ds (r :: rs)) = pendingTagged (intervalBook c pick next rs) ∧
      brokenTagged (intervalBook c pick ds (r :: rs)) q =
        losses r ds q + brokenTagged (intervalBook c pick next rs) q := by
  have ⟨hl, hb⟩ := initial_batch ds r rs q
  have tags : attachRows (waiting r ds ++ openedPromises c pick r) rs =
      attachRows (waiting r ds) rs ++ attachRows (openedPromises c pick r) rs := List.map_append
  have fresh : taggedOpenedPromises c pick (r :: rs) =
      attachRows (openedPromises c pick r) rs ++ taggedOpenedPromises c pick rs := rfl
  simp only [intervalBook, tags, fresh, List.append_assoc, pendingTagged_append,
    brokenTagged_append, hl, hb, Nat.add_assoc, and_self]

/-- Folding score updates across a list of rows agrees with the tagged promise book. -/
private theorem audit_rows (c : ScoringChoices) (pick : PromisePick) (rs : List PromiseLogRow)
    (s : ScoreState) (q : PeerId) :
    let a := rs.foldl (fun t r => updateScore c pick r t) s
    let os := intervalBook c pick s.promises rs
    a.promises = pendingTagged os ∧
      p7 a q = p7 s q + ((totalStrikes rs q + brokenTagged os q : Nat) : Rat) := by
  induction rs generalizing s with
  | nil =>
    have no : taggedOpenedPromises c pick [] = [] := rfl
    have live : pendingTagged (attachRows s.promises []) = s.promises := by
      unfold pendingTagged attachRows
      rw [List.filter_eq_self.mpr, List.map_map]
      · exact List.map_id _
      · intro x hx
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
        rfl
    have paid : brokenTagged (attachRows s.promises []) q = 0 := by
      unfold brokenTagged attachRows
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro x hx
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
        simp [promiseStatus]
    simp [intervalBook, no, live, paid, totalStrikes]
  | cons r rs ih =>
    obtain ⟨ha, hp⟩ := score_step c pick r s q
    obtain ⟨hl, hb⟩ := book_shift c pick s.promises r rs q
    obtain ⟨hl', hb'⟩ := ih (updateScore c pick r s)
    have count : totalStrikes (r :: rs) q = strikes r q + totalStrikes rs q := by
      unfold totalStrikes strikes
      rw [List.flatMap_cons, List.filter_append, List.length_append]
    simp only [List.foldl_cons]
    constructor
    · rw [hl', ha, hl]
    · rw [hb', ha, hp, count, hb, add_assoc, ← Nat.cast_add]
      congr 2
      omega

/-- Every scored-router action updates the score state via `updateScore`. -/
private theorem action_score
    -- The router parameters and scoring configuration.
    (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (sel : Select) (backoffMs pruneBackoffMs : Nat)
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    -- The action and router state.
    (a : PromiseAction) (s : ScoredRouter) :
    -- The updated score state equals applying `updateScore` to the logged row.
    (applyPromiseAction p cc c pick sel backoffMs pruneBackoffMs msgId validate a s).1.scoreState =
      updateScore c pick (a.1, a.2.isNone,
        (applyPromiseAction p cc c pick sel backoffMs pruneBackoffMs msgId validate a s).2)
        s.scoreState := by
  rcases a with ⟨t, a⟩
  cases a with
  | none => rfl
  | some a =>
    rcases a with ⟨q, rpc⟩ | m | ⟨topic, b⟩
    · rfl
    · simp only [applyPromiseAction, Option.elim_some, Sum.elim_inr, Sum.elim_inl,
        ScoredRouter.publish, publish, updateScore, Option.isNone_some, Bool.cond_false]
      split <;> simp [ScoreState.afterStep, ScoreState.promise]
    · cases b <;> rfl

/-- Running a list of actions updates the score state by folding `updateScore` over its rows. -/
private theorem segment_score (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (sel : Select) (backoffMs pruneBackoffMs : Nat)
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    (as : List PromiseAction) (s : ScoredRouter) :
    (runPromiseActions p cc c pick sel backoffMs pruneBackoffMs msgId validate as s).1.scoreState =
      (runPromiseActions p cc c pick sel backoffMs pruneBackoffMs msgId validate as s).2.foldl
        (fun a r => updateScore c pick r a) s.scoreState := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    let step := applyPromiseAction p cc c pick sel backoffMs pruneBackoffMs msgId validate a s
    change (runPromiseActions p cc c pick sel backoffMs pruneBackoffMs msgId validate as
        step.1).1.scoreState =
      (runPromiseActions p cc c pick sel backoffMs pruneBackoffMs msgId validate as
        step.1).2.foldl _ (updateScore c pick (a.1, a.2.isNone, step.2) s.scoreState)
    rw [ih, action_score]

/-- Apply an optional disconnect-and-reconnect gap to a scored router. -/
private def applyGap (c : ScoringChoices) (pick : PromisePick) (gap : Option PromiseGap)
    (s : ScoredRouter) : ScoredRouter :=
  gap.elim s fun g =>
    (s.disconnect c pick g.2.2.1 g.1).1.connect g.2.2.2 g.1 g.2.1

/-- Carry or reset a peer's behaviour penalty across an optional disconnect-and-reconnect gap. -/
private def carryPenalty (c : ScoringChoices) (gap : Option PromiseGap) (q : PeerId) (v : Rat) :
    Rat :=
  gap.elim v fun g =>
    cond (q == g.1 && (g.2.2.1 + c.retainScoreMs).ble g.2.2.2) 0 v

/-- Disconnecting a peer emits only mesh prunes, leaving promises and behaviour penalties intact. -/
private theorem disconnect_departures (c : ScoringChoices) (pick : PromisePick) (q a : PeerId)
    (now : Nat) (s : ScoredRouter) :
    let st := s.scoreState
    let after := st.afterStep c pick now (disconnect a s.router).2
    after.promises = st.promises ∧ p7 after q = p7 st q := by
  let es := (disconnect a s.router).2.events
  have fill : ∀ d, unfilled es d = true := by
    intro d
    unfold unfilled
    rw [Bool.not_eq_true', List.any_eq_false]
    intro e he
    obtain ⟨t, ps, _, _, rfl⟩ := disconnect_events he
    simp [isPromiseDelivery]
  have empty : (es.filter fun e => isImmediatePenalty e q) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨t, ps, _, _, rfl⟩ := disconnect_events he
    simp [isImmediatePenalty]
  have ⟨hl, hp⟩ := all_events c.scoreParams now es s.scoreState q
  rw [List.filter_eq_self.mpr (fun d _ => fill d)] at hl
  rw [empty] at hp
  constructor
  · change (es.foldl (fun t e => t.apply c.scoreParams now e) s.scoreState).promises
      ++ [] = s.scoreState.promises
    rw [List.append_nil, hl]
  · simp only [List.length_nil, Nat.cast_zero, add_zero] at hp
    exact hp

/-- Reconnecting can reset P7 when retention expires, while pending promises cross intact. -/
private theorem reconnect_gap (c : ScoringChoices) (pick : PromisePick) (gap : Option PromiseGap)
    (q : PeerId) (s : ScoredRouter) :
    (applyGap c pick gap s).scoreState.promises = s.scoreState.promises ∧
      p7 (applyGap c pick gap s).scoreState q = carryPenalty c gap q (p7 s.scoreState q) := by
  rcases gap with _ | ⟨a, ip, t, u⟩
  · exact ⟨rfl, rfl⟩
  let st := s.scoreState.afterStep c pick t (disconnect a s.router).2
  obtain ⟨hl, hp⟩ := disconnect_departures c pick q a t s
  refine ⟨hl, ?_⟩
  change p7 ((st.disconnect c t a).connect u a ip) q =
    cond (q == a && (t + c.retainScoreMs).ble u) 0 (p7 s.scoreState q)
  have base : p7 st q = p7 s.scoreState q := hp
  rw [← base]
  unfold p7
  by_cases h : q = a
  · subst a
    by_cases he : u < t + c.retainScoreMs
    · have keep : (t + c.retainScoreMs).ble u = false := by
        rw [Bool.eq_false_iff]
        intro hh
        rw [Nat.ble_eq] at hh
        exact Nat.not_le.mpr he hh
      rw [connect_disconnect c q ip st he]
      simp [keep]
    · have expired : t + c.retainScoreMs ≤ u := Nat.le_of_not_gt he
      have reset : (t + c.retainScoreMs).ble u = true := Nat.ble_eq.mpr expired
      rw [connect_expired u q ip _ (by rw [disconnect_entry]) expired]
      simp [reset]
  · simp only [ScoreState.connect, ScoreState.disconnect, entry_setEntry, h, ↓reduceIte,
      beq_false_of_ne h, Bool.false_and, Bool.cond_false]

/-- Pair of pending promises and one peer's behaviour penalty read from a scored router. -/
private def readView (s : ScoredRouter) (q : PeerId) : List Debt × Rat :=
  (s.scoreState.promises, p7 s.scoreState q)

/-- Joint replay invariant matching scored-router state to `trackPromiseReport` across intervals. -/
private theorem replay_intervals (p : GossipsubParameters) (cc : ClientChoices)
    (c : ScoringChoices) (pick : PromisePick) (sel : Select) (backoffMs pruneBackoffMs : Nat)
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    (xs : List PromiseInterval) (s : ScoredRouter) (q : PeerId) :
    let run := runPromiseIntervals p cc c pick sel backoffMs pruneBackoffMs msgId validate xs s
    readView run.1 q = run.2.foldl (trackPromiseReport c pick q) (readView s q) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    let a := runPromiseActions p cc c pick sel backoffMs pruneBackoffMs msgId validate i.1 s
    let next := applyGap c pick i.2 a.1
    change readView (runPromiseIntervals p cc c pick sel backoffMs pruneBackoffMs
        msgId validate xs next).1 q =
      (runPromiseIntervals p cc c pick sel backoffMs pruneBackoffMs
        msgId validate xs next).2.foldl (trackPromiseReport c pick q)
        (trackPromiseReport c pick q (readView s q) (a.2, i.2))
    rw [ih]
    apply congrArg ((runPromiseIntervals p cc c pick sel backoffMs pruneBackoffMs
      msgId validate xs next).2.foldl (trackPromiseReport c pick q))
    have ⟨hl, hp⟩ := audit_rows c pick a.2 s.scoreState q
    have ⟨pl, pp⟩ := reconnect_gap c pick i.2 q a.1
    have state : a.1.scoreState =
        a.2.foldl (fun v r => updateScore c pick r v) s.scoreState :=
      segment_score p cc c pick sel backoffMs pruneBackoffMs msgId validate i.1 s
    apply Prod.ext
    · change next.scoreState.promises = _
      rw [pl, state, hl]
      rfl
    · change p7 next.scoreState q = _
      rw [pp, state, hp]
      rfl

end Helpers

/-- Pending IWANT promises after a scored-router trace are determined by the emitted log alone. -/
theorem scoredRouter_promises_of_trace
    -- The router parameters and client choices.
    (p : GossipsubParameters) (cc : ClientChoices)
    -- The scoring choices, promise picker and peer selector.
    (c : ScoringChoices) (pick : PromisePick) (sel : Select)
    -- The GRAFT backoff and PRUNE backoff durations.
    (backoffMs pruneBackoffMs : Nat)
    -- The message ID function and application validator.
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    -- The initial scored router, peer and interval trace.
    (s : ScoredRouter) (peer : PeerId) (intervals : List PromiseInterval) :
    -- The final scored router and emitted interval reports.
    let run :=
      runPromiseIntervals p cc c pick sel backoffMs pruneBackoffMs msgId validate intervals s
    -- The pending IWANT promises equal the first component of folding the log reports.
    run.1.scoreState.promises =
      (run.2.foldl (trackPromiseReport c pick peer)
        (s.scoreState.promises, (s.scoreState.entry peer).counters.behaviourPenalty)).1 :=
  congrArg Prod.fst
    (replay_intervals p cc c pick sel backoffMs pruneBackoffMs msgId validate intervals s peer)

/-- A peer's behaviour penalty after a scored-router trace is determined by the emitted log. -/
theorem scoredRouter_behaviourPenalty_of_trace
    -- The router parameters and client choices.
    (p : GossipsubParameters) (cc : ClientChoices)
    -- The scoring choices, promise picker and peer selector.
    (c : ScoringChoices) (pick : PromisePick) (sel : Select)
    -- The GRAFT backoff and PRUNE backoff durations.
    (backoffMs pruneBackoffMs : Nat)
    -- The message ID function and application validator.
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    -- The initial scored router, peer and interval trace.
    (s : ScoredRouter) (peer : PeerId) (intervals : List PromiseInterval) :
    -- The final scored router and emitted interval reports.
    let run :=
      runPromiseIntervals p cc c pick sel backoffMs pruneBackoffMs msgId validate intervals s
    -- The peer's behaviour penalty equals the second component of folding the log reports.
    (run.1.scoreState.entry peer).counters.behaviourPenalty =
      (run.2.foldl (trackPromiseReport c pick peer)
        (s.scoreState.promises, (s.scoreState.entry peer).counters.behaviourPenalty)).2 :=
  congrArg Prod.snd
    (replay_intervals p cc c pick sel backoffMs pruneBackoffMs msgId validate intervals s peer)

end EthLib.Networking.Proofs.Gossip.Promises
