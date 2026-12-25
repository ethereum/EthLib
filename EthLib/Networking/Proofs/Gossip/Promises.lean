module

public import EthLib.Networking.Proofs.Gossip.Scoring

/-!
# Proofs: one IWANT promise along a run of the scored router

An ID that an IWANT asks for must arrive in time, from any peer ([Spam Protection Measures][spam]).

This module compares runs of the scored router with and without one such promise.

A delivery of the ID, a decay that forgets the advertiser or a late heartbeat ends the comparison.

[spam]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#spam-protection-measures
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Promises

open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Scoring

/-- One scored router call, with its choices and its time; the times need not increase. -/
inductive ScoredCall where
  | connect (now : Nat) (peer : PeerId) (ip : ByteArray)
  | disconnect (c : ScoringChoices) (pick : PromisePick) (now : Nat) (peer : PeerId)
  | receiveRpc (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
      (pick : PromisePick) (backoffMs pruneBackoffMs : Nat) (msgId : Message → MessageId)
      (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc)
  | publish (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices) (sel : Select)
      (msgId : Message → MessageId) (now : Nat) (m : Message)
  | join (p : GossipsubParameters) (c : ScoringChoices) (pick : PromisePick) (sel : Select)
      (now : Nat) (topic : String)
  | leave (cc : ClientChoices) (c : ScoringChoices) (pick : PromisePick) (now : Nat)
      (topic : String)
  | heartbeat (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
      (pick : PromisePick) (sel : Select) (now : Nat)
  | decay (c : ScoringChoices) (now : Nat)

/-- Run one call, with empty output for a connection or a decay. -/
def ScoredCall.run (r : ScoredRouter) : ScoredCall → ScoredRouter × RouterOutput
  | .connect now q ip => (r.connect now q ip, {})
  | .disconnect c pick now q => r.disconnect c pick now q
  | .receiveRpc p cc c pick b pb mid v now src rpc =>
    r.receiveRpc p cc c pick b pb mid v now src rpc
  | .publish p cc c sel mid now m => r.publish p cc c sel mid now m
  | .join p c pick sel now t => r.join p c pick sel now t
  | .leave cc c pick now t => r.leave cc c pick now t
  | .heartbeat p cc c pick sel now => r.heartbeat p cc c pick sel now
  | .decay c now => (r.decay c now, {})

/-- The first score is the second with one promise inserted at one position, maybe a repeat. -/
def OneExtraPromise (q : PeerId) (id : MessageId) (d : Nat) (s t : ScoreState) : Prop :=
  ∃ left right, t.promises = left ++ right ∧
    s = { t with promises := left ++ (q, id, d) :: right }

/-- A delivery of the ID from any peer, first or repeated, whatever the topic or validation. -/
def Delivered (id : MessageId) (events : List (PeerId × ScoreEvent)) : Prop :=
  ∃ peer topic, (∃ result, (peer, .firstDelivery topic id result) ∈ events) ∨
    (peer, .duplicate topic id) ∈ events

open scoped Classical in
/-- Follow one promise until a delivery, a decay that forgets its peer, or a late heartbeat.

At each earlier step the routers differ only by that occurrence. -/
def TracksPromise (q : PeerId) (id : MessageId) (d : Nat) (r without : ScoredRouter) :
    List ScoredCall → Prop
  | [] => r.router = without.router ∧ OneExtraPromise q id d r.scoreState without.scoreState
  | a :: rest =>
    let next := (a.run r).1
    let other := (a.run without).1
    let later := TracksPromise q id d next other rest
    r.router = without.router ∧ OneExtraPromise q id d r.scoreState without.scoreState ∧
      match a with
      -- A delivery of the ID, first or repeated, makes the routers equal.
      | .receiveRpc .. =>
        if Delivered id (a.run r).2.events then next = other else later
      -- A decay that forgets the advertiser makes them equal too.
      | .decay _ now =>
        if (r.scoreState.entry q).expires.all (now < ·) then later else next = other
      | .heartbeat _ _ _ _ _ now =>
        if d < now then
          -- The routers, the deliveries and the remaining promises agree, and this one is gone.
          next.router = other.router ∧
          next.scoreState.deliveries = other.scoreState.deliveries ∧
          next.scoreState.promises = other.scoreState.promises ∧
          (q, id, d) ∉ next.scoreState.promises ∧
          -- The peer of the promise gets one more behaviour penalty, and no other entry changes.
          (∀ peer, peer ≠ q → next.scoreState.entry peer = other.scoreState.entry peer) ∧
          next.scoreState.entry q =
            { other.scoreState.entry q with
              counters := (other.scoreState.entry q).counters.penalize }
        else later
      | _ => later

variable {q : PeerId} {id : MessageId} {d : Nat} {s t : ScoreState}

private theorem OneExtraPromise.apply (h : OneExtraPromise q id d s t) (params : ScoreParams)
    (now : Nat) (event : PeerId × ScoreEvent) (hn : ¬Delivered id [event]) :
    OneExtraPromise q id d (s.apply params now event) (t.apply params now event) := by
  obtain ⟨l, r, ht, rfl⟩ := h
  obtain ⟨peer, e⟩ := event
  cases e with
  | firstDelivery topic other result =>
    have hne : id ≠ other := by
      rintro rfl
      exact hn ⟨peer, topic, Or.inl ⟨result, by simp⟩⟩
    refine ⟨l.filter (·.2.1 != other), r.filter (·.2.1 != other), ?_⟩
    cases result <;> simp [ScoreState.apply, ScoreState.fulfil, ScoreState.modify,
      ScoreState.setEntry, ScoreState.entry, ht, List.filter_append, hne]
  | duplicate topic other =>
    have hne : id ≠ other := by
      rintro rfl
      exact hn ⟨peer, topic, Or.inr (by simp)⟩
    refine ⟨l.filter (·.2.1 != other), r.filter (·.2.1 != other), ?_⟩
    simp only [ScoreState.apply, deliveries_fulfil]
    split
    · rename_i record _
      have same : ({ t with promises := l ++ (q, id, d) :: r } : ScoreState).nearFirst
          params now peer topic record = t.nearFirst params now peer topic record := rfl
      cases hn : t.nearFirst params now peer topic record <;>
        simp only [nearFirst_fulfil, same, hn, Bool.false_eq_true, ↓reduceIte] <;>
        simp [ScoreState.fulfil, ScoreState.modify, ScoreState.setEntry, ScoreState.entry, ht,
          List.filter_append, hne]
    · simp [ScoreState.fulfil, ht, List.filter_append, hne]
  | partialDelivery topic result =>
    cases result <;> exact ⟨l, r, ht, rfl⟩
  | _ => exact ⟨l, r, ht, rfl⟩

private theorem OneExtraPromise.events (h : OneExtraPromise q id d s t) (params : ScoreParams)
    (now : Nat) (es : List (PeerId × ScoreEvent)) :
    let run := fun st => es.foldl (·.apply params now) st
    (Delivered id es → run s = run t) ∧
      (¬Delivered id es → OneExtraPromise q id d (run s) (run t)) := by
  induction es generalizing s t with
  | nil => simp [Delivered, h]
  | cons e es ih =>
    have hd : Delivered id (e :: es) ↔ Delivered id [e] ∨ Delivered id es := by
      simp only [Delivered, List.mem_cons, List.not_mem_nil, or_false, exists_or]
      exact or_or_or_comm
    simp only [List.foldl_cons, hd]
    by_cases he : Delivered id [e]
    · -- Both runs fulfil the promises of the ID, this one included, and then agree.
      obtain ⟨l, r, ht, rfl⟩ := h
      have hf : ({ t with promises := l ++ (q, id, d) :: r } : ScoreState).fulfil id =
          t.fulfil id := by
        simp [ScoreState.fulfil, ht, List.filter_append]
      obtain ⟨peer, topic, ⟨result, he⟩ | he⟩ := he
      · obtain rfl := List.mem_singleton.mp he
        have eq : ({ t with promises := l ++ (q, id, d) :: r } : ScoreState).apply
            params now (peer, .firstDelivery topic id result) =
            t.apply params now (peer, .firstDelivery topic id result) := by
          simp only [ScoreState.apply, hf]
        simp [eq, Delivered]
      · obtain rfl := List.mem_singleton.mp he
        have eq : ({ t with promises := l ++ (q, id, d) :: r } : ScoreState).apply
            params now (peer, .duplicate topic id) =
            t.apply params now (peer, .duplicate topic id) := by
          simp only [ScoreState.apply, hf]
        simp [eq, Delivered]
    · simpa only [he, false_or] using ih (h.apply params now e he)

private theorem OneExtraPromise.afterStep (h : OneExtraPromise q id d s t) (c : ScoringChoices)
    (pick : PromisePick) (now : Nat) (out : RouterOutput) (hn : ¬Delivered id out.events) :
    OneExtraPromise q id d (s.afterStep c pick now out) (t.afterStep c pick now out) := by
  obtain ⟨l, r, ht, hs⟩ := (h.events c.scoreParams now out.events).2 hn
  -- Both calls append the same new promises after all the old ones.
  refine ⟨l, r ++ (({} : ScoreState).promise c pick now out).promises, ?_⟩
  simp only [ScoreState.afterStep, hs, ScoreState.promise, ht, List.nil_append,
    List.append_assoc, List.cons_append, and_self]

private theorem OneExtraPromise.decay (h : OneExtraPromise q id d s t) (c : ScoringChoices)
    (now : Nat) (hk : (s.entry q).expires.all (now < ·) = true) :
    OneExtraPromise q id d (s.decay c now) (t.decay c now) := by
  obtain ⟨l, r, ht, rfl⟩ := h
  let keep := fun e : PeerId × MessageId × Nat => (t.entry e.1).expires.all (now < ·)
  refine ⟨l.filter keep, r.filter keep, ?_⟩
  simp [ScoreState.decay, ScoreState.entry, keep, ht, List.filter_append] at hk ⊢
  simp [hk]

private theorem penalize_promises (es : List (PeerId × MessageId × Nat)) (st : ScoreState) :
    (es.foldl (fun a e => a.modify e.1 (·.penalize)) st).promises = st.promises := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih => exact ih _

private theorem penalize_deliveries (es : List (PeerId × MessageId × Nat)) (st : ScoreState) :
    (es.foldl (fun a e => a.modify e.1 (·.penalize)) st).deliveries = st.deliveries := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih => exact ih _

private theorem entry_foldl_penalize (es : List (PeerId × MessageId × Nat)) (st : ScoreState)
    (peer : PeerId) :
    (es.foldl (fun a e => a.modify e.1 (·.penalize)) st).entry peer =
      { st.entry peer with
        counters := PeerCounters.penalize^[(es.filter (·.1 == peer)).length]
          (st.entry peer).counters } := by
  induction es generalizing st with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih, entry_modify]
    by_cases h : peer = e.1
    · subst h
      simp [Function.iterate_succ_apply]
    · simp [h, Ne.symm h]

private theorem OneExtraPromise.penalize (h : OneExtraPromise q id d s t)
    (es : List (PeerId × MessageId × Nat)) :
    OneExtraPromise q id d (es.foldl (fun a e => a.modify e.1 (·.penalize)) s)
      (es.foldl (fun a e => a.modify e.1 (·.penalize)) t) := by
  induction es generalizing s t with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨l, r, ht, rfl⟩ := h
    simp only [List.foldl_cons]
    apply ih
    exact ⟨l, r, ht, rfl⟩

private theorem OneExtraPromise.breakPromises (h : OneExtraPromise q id d s t) (now : Nat)
    (hd : ¬d < now) :
    OneExtraPromise q id d (s.breakPromises now) (t.breakPromises now) := by
  -- This promise is not overdue, even at its deadline, so both runs penalize the same promises.
  have same : s.promises.filter (·.2.2 < now) = t.promises.filter (·.2.2 < now) := by
    obtain ⟨l, r, ht, rfl⟩ := h
    simp [ht, List.filter_append, hd]
  unfold ScoreState.breakPromises
  rw [same]
  apply OneExtraPromise.penalize
  obtain ⟨l, r, ht, rfl⟩ := h
  let keep := fun e : PeerId × MessageId × Nat => !(e.2.2 < now)
  refine ⟨l.filter keep, r.filter keep, ?_⟩
  simp [ht, List.filter_append, hd, keep]

private theorem OneExtraPromise.overdue (h : OneExtraPromise q id d s t) (now : Nat)
    -- The heartbeat comes strictly after the deadline.
    (hd : d < now) :
    -- The deliveries and the promises left agree.
    (s.breakPromises now).deliveries = (t.breakPromises now).deliveries ∧
    (s.breakPromises now).promises = (t.breakPromises now).promises ∧
    -- No other entry changes.
    (∀ peer, peer ≠ q →
      (s.breakPromises now).entry peer = (t.breakPromises now).entry peer) ∧
    -- The peer of the promise gets one more behaviour penalty.
    (s.breakPromises now).entry q =
      { (t.breakPromises now).entry q with
        counters := ((t.breakPromises now).entry q).counters.penalize } := by
  obtain ⟨l, r, ht, rfl⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ScoreState.breakPromises, penalize_deliveries]
  · simp only [ScoreState.breakPromises, penalize_promises]
    simp [ht, List.filter_append, hd]
  · -- Another peer has the same promises past the deadline in both states.
    intro peer hp
    simp only [ScoreState.breakPromises, entry_foldl_penalize]
    simp [ScoreState.entry, ht, List.filter_append, hd, Ne.symm hp]
  · -- Count both sides of the chosen position, including any identical entries.
    simp only [ScoreState.breakPromises, entry_foldl_penalize]
    simp [ScoreState.entry, ht, List.filter_append, hd, ← Nat.add_assoc,
      Function.iterate_succ_apply']

private theorem no_delivery_heartbeat (p : GossipsubParameters) (cc : ClientChoices) (sel : Select)
    (rank : Rank) (standing : PeerId → Standing) (now : Nat) (r : RouterState) :
    ¬Delivered id (heartbeat p cc sel rank standing now r).2.events := by
  simp [Delivered, heartbeat]

private theorem no_delivery_join (p : GossipsubParameters) (sel : Select)
    (standing : PeerId → Standing) (now : Nat) (topic : String) (r : RouterState) :
    ¬Delivered id (join p sel standing now topic r).2.events := by
  unfold join
  split <;> simp [Delivered]

private theorem no_delivery_leave (cc : ClientChoices) (now : Nat) (topic : String)
    (r : RouterState) : ¬Delivered id (leave cc now topic r).2.events := by
  unfold leave
  split <;> simp [Delivered]

private theorem OneExtraPromise.disconnected (h : OneExtraPromise q id d s t) (c : ScoringChoices)
    (now : Nat) (peer : PeerId) :
    OneExtraPromise q id d (s.disconnect c now peer) (t.disconnect c now peer) := by
  obtain ⟨l, r, ht, rfl⟩ := h
  exact ⟨l, r, ht, rfl⟩

/-- Two routers with one state, and scores one promise apart, stay related along any calls. -/
theorem OneExtraPromise.tracksPromise (h : OneExtraPromise q id d s t) (router : RouterState)
    (calls : List ScoredCall) :
    TracksPromise q id d { router, scoreState := s } { router, scoreState := t } calls := by
  induction calls generalizing router s t with
  | nil => exact ⟨rfl, h⟩
  | cons a rest ih =>
    rw [TracksPromise.eq_def]
    dsimp only
    refine ⟨rfl, h, ?_⟩
    -- Standing and rank do not read promises, so the two routers make the same choices.
    obtain ⟨l, r, ht, rfl⟩ := h
    let st : ScoreState := { t with promises := l ++ (q, id, d) :: r }
    have hextra : OneExtraPromise q id d st t := ⟨l, r, ht, rfl⟩
    cases a with
    | connect now peer ip =>
      apply ih
      exact ⟨l, r, ht, rfl⟩
    | publish => exact ih hextra _
    | disconnect c pick now peer =>
      have he := hextra.afterStep c pick now (disconnect peer router).2 (by
        simp [Delivered, disconnect])
      exact ih (he.disconnected c now peer) _
    | join p c pick sel now topic =>
      exact ih (hextra.afterStep c pick now _ (no_delivery_join p sel _ now topic router)) _
    | leave cc c pick now topic =>
      exact ih (hextra.afterStep c pick now _ (no_delivery_leave cc now topic router)) _
    | receiveRpc p cc c pick b pb mid v now src rpc =>
      let out := (receiveRpc p cc b pb (c.standing now t) mid v now src rpc router).2
      dsimp only
      split
      · rename_i hd
        have he := (hextra.events c.scoreParams now out.events).1 hd
        exact congrArg (fun score => ScoredRouter.mk _ (score.promise c pick now out)) he
      · rename_i hd
        exact ih (hextra.afterStep c pick now out hd) _
    | decay c now =>
      dsimp only
      split
      · rename_i hk
        exact ih (hextra.decay c now hk) _
      · rename_i hk
        simp only [ScoreState.entry] at hk
        simp [ScoredCall.run, ScoredRouter.decay, ScoreState.decay, ScoreState.entry, ht,
          List.filter_append, hk]
    | heartbeat p cc c pick sel now =>
      -- The heartbeat applies its mesh events before it breaks any promises.
      have he := hextra.afterStep c pick now _
        (no_delivery_heartbeat p cc sel (c.rank now t) (c.standing now t) now router)
      dsimp only
      split
      · rename_i hd
        obtain ⟨hdel, hp, hne, hq⟩ := he.overdue now hd
        refine ⟨rfl, hdel, hp, ?_, hne, hq⟩
        simp only [ScoredCall.run, ScoredRouter.heartbeat, ScoreState.breakPromises,
          penalize_promises]
        simp [hd]
      · rename_i hd
        exact ih (he.breakPromises now hd) _

/-- A promise opened by a scored RPC belongs to the sender, and is followed along later calls.

The two runs differ only by this promise until a delivery or a decay makes them equal.

An overdue heartbeat turns it into one more behaviour penalty of the sender. -/
theorem tracksPromise_of_receiveRpc
    -- The router and its choices for the RPC.
    (r : ScoredRouter) (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (backoffMs pruneBackoffMs : Nat) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc)
    {next : ScoredRouter} {out : RouterOutput}
    {left right : List (PeerId × MessageId × Nat)}
    -- The RPC returns this state and output.
    (step : r.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate now src rpc =
      (next, out))
    -- The output opens these new promises, with the chosen one between the left and right lists.
    --
    -- Its position picks one occurrence, even if another has the same peer, ID and deadline.
    (opened : (({} : ScoreState).promise c pick now out).promises =
      left ++ (q, id, d) :: right) :
    -- The promise belongs to the sender of the advertisement.
    q = src ∧
    -- Its deadline is the IWANT follow-up time after this RPC.
    d = now + c.iwantFollowupMs ∧
    -- The old promises that survived the events of the RPC precede the new ones.
    next.scoreState.promises =
      (out.events.foldl (·.apply c.scoreParams now) r.scoreState).promises ++ left ++
        (q, id, d) :: right ∧
    -- Follow any later calls, omitting just this occurrence in the comparison.
    ∀ calls, TracksPromise q id d next
      { next with scoreState := { next.scoreState with promises :=
          (out.events.foldl (·.apply c.scoreParams now) r.scoreState).promises ++ left ++ right } }
      calls := by
  -- Identify the IWANT that opened this entry.
  have member : (q, id, d) ∈ (({} : ScoreState).promise c pick now out).promises := by
    rw [opened]
    simp
  simp only [ScoreState.promise, List.nil_append, List.mem_flatMap, List.mem_filterMap] at member
  obtain ⟨⟨peer, ctl⟩, hc, w, hw, hwant⟩ := member
  obtain ⟨chosen, _, eq⟩ := Option.map_eq_some_iff.mp hwant
  cases eq
  have hs := congrArg Prod.fst step
  have ho := congrArg Prod.snd step
  dsimp only at hs ho
  subst next out
  have hsrc := (Router.receiveRpc_ihave p cc backoffMs pruneBackoffMs
    (c.standing now r.scoreState) msgId validate now src rpc r.router hc hw).1
  let response := r.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate now src rpc
  -- The events of the opening RPC precede the creation of its promises.
  let old := (response.2.events.foldl (·.apply c.scoreParams now) r.scoreState).promises
  have appended : response.1.scoreState.promises =
      old ++ left ++ (peer, id, now + c.iwantFollowupMs) :: right := by
    rw [List.append_assoc, ← opened]
    rfl
  refine ⟨hsrc, rfl, appended, fun calls => ?_⟩
  apply OneExtraPromise.tracksPromise
  refine ⟨old ++ left, right, rfl, ?_⟩
  exact congrArg (fun ps => { response.1.scoreState with promises := ps }) appended

end EthLib.Networking.Proofs.Gossip.Promises
