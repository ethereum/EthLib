module

public import EthLib.Networking.Proofs.Gossip.Scoring

/-!
# One IWANT promise along a run of the scored router

Compare calls with and without one promise from [Spam Protection Measures][spam].

The first delivery, expiry at decay or overdue heartbeat settles the comparison.

[spam]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#spam-protection-measures
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Promises

open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Scoring

/-- One scored router call.

The application supplies the heartbeats and decay intervals in order. -/
inductive Call where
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
def Call.run (r : ScoredRouter) : Call → ScoredRouter × RouterOutput
  | .connect now q ip => (r.connect now q ip, {})
  | .disconnect c pick now q => r.disconnect c pick now q
  | .receiveRpc p cc c pick b pb mid v now src rpc =>
    r.receiveRpc p cc c pick b pb mid v now src rpc
  | .publish p cc c sel mid now m => r.publish p cc c sel mid now m
  | .join p c pick sel now t => r.join p c pick sel now t
  | .leave cc c pick now t => r.leave cc c pick now t
  | .heartbeat p cc c pick sel now => r.heartbeat p cc c pick sel now
  | .decay c now => (r.decay c now, {})

/-- The first score state has just one extra occurrence, even among identical entries. -/
def Extra (q : PeerId) (id : MessageId) (d : Nat) (s t : ScoreState) : Prop :=
  ∃ left right, t.promises = left ++ right ∧
    s = { t with promises := left ++ (q, id, d) :: right }

/-- A first delivery from any peer, whatever the topic or validation result. -/
def Delivered (id : MessageId) (events : List (PeerId × ScoreEvent)) : Prop :=
  ∃ peer topic result, (peer, .firstDelivery topic id result) ∈ events

open scoped Classical in
/-- Follow one occurrence until its first delivery, expiry at decay or overdue heartbeat.

At each earlier step the routers differ only by that occurrence.

A delivery or expiry makes them equal, and a break leaves one extra unit in the peer counter. -/
def Tracks (q : PeerId) (id : MessageId) (d : Nat) (r without : ScoredRouter) :
    List Call → Prop
  | [] => r.router = without.router ∧ Extra q id d r.scoreState without.scoreState
  | a :: rest =>
    let next := (a.run r).1
    let other := (a.run without).1
    let later := Tracks q id d next other rest
    r.router = without.router ∧ Extra q id d r.scoreState without.scoreState ∧
      match a with
      | .receiveRpc .. =>
        if Delivered id (a.run r).2.events then next = other else later
      | .decay _ now =>
        if (r.scoreState.entry q).expires.all (now < ·) then later else next = other
      | .heartbeat _ _ _ _ _ now =>
        if d < now then
          next.scoreState.promises = other.scoreState.promises ∧
          (q, id, d) ∉ next.scoreState.promises ∧
          (next.scoreState.entry q).counters.behaviourPenalty =
            (other.scoreState.entry q).counters.behaviourPenalty + 1
        else later
      | _ => later

variable {q : PeerId} {id : MessageId} {d : Nat} {s t : ScoreState}

private theorem Extra.apply (h : Extra q id d s t) (params : ScoreParams) (now : Nat)
    (event : PeerId × ScoreEvent) (hn : ¬Delivered id [event]) :
    Extra q id d (s.apply params now event) (t.apply params now event) := by
  obtain ⟨l, r, ht, rfl⟩ := h
  obtain ⟨peer, e⟩ := event
  cases e with
  | firstDelivery topic other result =>
    have hne : id ≠ other := by
      rintro rfl
      exact hn ⟨peer, topic, result, by simp⟩
    refine ⟨l.filter (·.2.1 != other), r.filter (·.2.1 != other), ?_⟩
    cases result <;> simp [ScoreState.apply, ScoreState.modify, ScoreState.setEntry,
      ScoreState.entry, ht, List.filter_append, hne]
  | duplicate topic other =>
    refine ⟨l, r, ?_⟩
    simp only [ScoreState.apply]
    split
    · rename_i record _
      have same : ({ t with promises := l ++ (q, id, d) :: r } : ScoreState).nearFirst
          params now peer topic record = t.nearFirst params now peer topic record := rfl
      cases hn : t.nearFirst params now peer topic record <;>
        simp [same, hn, ScoreState.modify, ScoreState.setEntry, ScoreState.entry, ht]
    · exact ⟨ht, rfl⟩
  | partialDelivery topic result =>
    cases result <;> exact ⟨l, r, ht, rfl⟩
  | _ => exact ⟨l, r, ht, rfl⟩

private theorem Extra.events (h : Extra q id d s t) (params : ScoreParams) (now : Nat)
    (es : List (PeerId × ScoreEvent)) :
    let run := fun st => es.foldl (·.apply params now) st
    (Delivered id es → run s = run t) ∧ (¬Delivered id es → Extra q id d (run s) (run t)) := by
  induction es generalizing s t with
  | nil => simp [Delivered, h]
  | cons e es ih =>
    have hd : Delivered id (e :: es) ↔ Delivered id [e] ∨ Delivered id es := by
      simp [Delivered, exists_or]
    simp only [List.foldl_cons, hd]
    by_cases he : Delivered id [e]
    · obtain ⟨peer, topic, result, he⟩ := he
      obtain rfl := List.mem_singleton.mp he
      obtain ⟨l, r, ht, rfl⟩ := h
      have eq : ∀ v, ({ t with promises := l ++ (q, id, d) :: r } : ScoreState).apply
          params now (peer, .firstDelivery topic id v) =
          t.apply params now (peer, .firstDelivery topic id v) := by
        intro v
        cases v <;> simp [ScoreState.apply, ht, List.filter_append]
      simp [eq, Delivered]
    · simpa only [he, false_or] using ih (h.apply params now e he)

private theorem Extra.afterStep (h : Extra q id d s t) (c : ScoringChoices) (pick : PromisePick)
    (now : Nat) (out : RouterOutput) (hn : ¬Delivered id out.events) :
    Extra q id d (s.afterStep c pick now out) (t.afterStep c pick now out) := by
  obtain ⟨l, r, ht, hs⟩ := (h.events c.scoreParams now out.events).2 hn
  -- Both calls append the same new promises after all the old ones.
  refine ⟨l, r ++ (({} : ScoreState).promise c pick now out).promises, ?_⟩
  simp only [ScoreState.afterStep, hs, ScoreState.promise, ht, List.nil_append,
    List.append_assoc, List.cons_append, and_self]

private theorem Extra.decay (h : Extra q id d s t) (c : ScoringChoices) (now : Nat)
    (hk : (s.entry q).expires.all (now < ·) = true) :
    Extra q id d (s.decay c now) (t.decay c now) := by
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

private theorem Extra.penalize (h : Extra q id d s t) (es : List (PeerId × MessageId × Nat)) :
    Extra q id d (es.foldl (fun a e => a.modify e.1 (·.penalize)) s)
      (es.foldl (fun a e => a.modify e.1 (·.penalize)) t) := by
  induction es generalizing s t with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨l, r, ht, rfl⟩ := h
    simp only [List.foldl_cons]
    apply ih
    exact ⟨l, r, ht, rfl⟩

private theorem Extra.breakPromises (h : Extra q id d s t) (now : Nat) (hd : ¬d < now) :
    Extra q id d (s.breakPromises now) (t.breakPromises now) := by
  -- Both runs penalize the same other promises, including at the deadline itself.
  have same : s.promises.filter (·.2.2 < now) = t.promises.filter (·.2.2 < now) := by
    obtain ⟨l, r, ht, rfl⟩ := h
    simp [ht, List.filter_append, hd]
  unfold ScoreState.breakPromises
  rw [same]
  apply Extra.penalize
  obtain ⟨l, r, ht, rfl⟩ := h
  let keep := fun e : PeerId × MessageId × Nat => !(e.2.2 < now)
  refine ⟨l.filter keep, r.filter keep, ?_⟩
  simp [ht, List.filter_append, hd, keep]

private theorem Extra.overdue (h : Extra q id d s t) (now : Nat) (hd : d < now) :
    (s.breakPromises now).promises = (t.breakPromises now).promises ∧
    ((s.breakPromises now).entry q).counters.behaviourPenalty =
      ((t.breakPromises now).entry q).counters.behaviourPenalty + 1 := by
  obtain ⟨l, r, ht, rfl⟩ := h
  constructor
  · simp only [ScoreState.breakPromises, penalize_promises]
    simp [ht, List.filter_append, hd]
  · -- Count both sides of the chosen position, including any identical entries.
    rw [breakPromises_count, breakPromises_count]
    simp [ScoreState.entry, ht, List.filter_append, hd, add_comm, add_left_comm]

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

private theorem Extra.disconnected (h : Extra q id d s t) (c : ScoringChoices) (now : Nat)
    (peer : PeerId) : Extra q id d (s.disconnect c now peer) (t.disconnect c now peer) := by
  obtain ⟨l, r, ht, rfl⟩ := h
  exact ⟨l, r, ht, rfl⟩

private theorem Extra.tracks (h : Extra q id d s t) (router : RouterState) (calls : List Call) :
    Tracks q id d { router, scoreState := s } { router, scoreState := t } calls := by
  induction calls generalizing router s t with
  | nil => exact ⟨rfl, h⟩
  | cons a rest ih =>
    rw [Tracks.eq_def]
    dsimp only
    refine ⟨rfl, h, ?_⟩
    -- Standing and rank do not read promises, so the two routers make the same choices.
    obtain ⟨l, r, ht, rfl⟩ := h
    let st : ScoreState := { t with promises := l ++ (q, id, d) :: r }
    have hextra : Extra q id d st t := ⟨l, r, ht, rfl⟩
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
        simp [Call.run, ScoredRouter.decay, ScoreState.decay, ScoreState.entry, ht,
          List.filter_append, hk]
    | heartbeat p cc c pick sel now =>
      -- The heartbeat applies its mesh events before it breaks any promises.
      have he := hextra.afterStep c pick now _
        (no_delivery_heartbeat p cc sel (c.rank now t) (c.standing now t) now router)
      dsimp only
      split
      · rename_i hd
        obtain ⟨hp, hc⟩ := he.overdue now hd
        refine ⟨hp, ?_, hc⟩
        simp only [Call.run, ScoredRouter.heartbeat, ScoreState.breakPromises, penalize_promises]
        simp [hd]
      · rename_i hd
        exact ih (he.breakPromises now hd) _

/-- One promise opened by a scored RPC contributes once if it survives to an overdue heartbeat. -/
theorem tracks_of_receiveRpc
    -- The router and its choices for the RPC.
    (r : ScoredRouter) (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (backoffMs pruneBackoffMs : Nat) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc)
    {next : ScoredRouter} {out : RouterOutput}
    {left right : List (PeerId × MessageId × Nat)}
    -- The RPC returns this state and output.
    (step : r.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate now src rpc =
      (next, out))
    -- On an empty score the same output opens just the new promises.
    --
    -- Select one by its position, even if another has the same peer, ID and deadline.
    (opened : (({} : ScoreState).promise c pick now out).promises =
      left ++ (q, id, d) :: right) :
    -- The promise belongs to the sender of the advertisement.
    q = src ∧
    -- Its deadline starts at this RPC.
    d = now + c.iwantFollowupMs ∧
    -- The old promises that survived the RPC precede the new ones.
    ∃ old, next.scoreState.promises = old ++ left ++ (q, id, d) :: right ∧
      -- Follow any subsequent calls, omitting just this occurrence in the comparison.
      ∀ calls, Tracks q id d next
        { next with scoreState := { next.scoreState with promises := old ++ left ++ right } }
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
  refine ⟨hsrc, rfl, old, appended, fun calls => ?_⟩
  apply Extra.tracks
  refine ⟨old ++ left, right, rfl, ?_⟩
  exact congrArg (fun ps => { response.1.scoreState with promises := ps }) appended

end EthLib.Networking.Proofs.Gossip.Promises
