module

public import EthLib.Networking.Gossip.Scoring
public import EthLib.Networking.Proofs.Gossip.Router
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Proofs: the counters of the gossipsub score along the events of the router

- Each event changes exactly the counter that gossipsub v1.1 or v1.3 names, for its peer alone.
- A GRAFT within the backoff, late extensions or unrequested partial data raise the penalty `P₇`.
- A partial delivery that the application reports counts as a first or an invalid delivery.
- A promise past its deadline raises the behaviour penalty of its peer by at least one.
- The peers on the IP address of a peer come from the table of the score.
- A peer that reconnects within `RetainScore` gets its counters back, and one after it none.
- A decay keeps the counters of each peer still remembered, decayed.
- The scored router reads the standing of each peer from its score.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Scoring

open EthLib.Networking.Gossip

/-- The entry of a peer after the entry of one peer is replaced. -/
theorem entry_setEntry (st : ScoreState) (q q' : PeerId) (e : PeerEntry) :
    (st.setEntry q e).entry q' = if q' = q then e else st.entry q' := by
  unfold ScoreState.entry ScoreState.setEntry
  by_cases h : q' = q
  · subst h; simp [List.lookup]
  · have : (q' == q) = false := by simpa using h
    simp [List.lookup, this, h, List.lookup_filter_bne_of_ne _ h]

/-- The entry of a peer after the counters of one peer change. -/
theorem entry_modify (st : ScoreState) (q q' : PeerId) (f : PeerCounters → PeerCounters) :
    (st.modify q f).entry q' =
      if q' = q then { st.entry q with counters := f (st.entry q).counters } else st.entry q' :=
  entry_setEntry _ _ _ _

/-- Changing the counters of a peer changes the entry of no other peer. -/
theorem entry_modify_ne (st : ScoreState) {q q' : PeerId} (h : q' ≠ q)
    (f : PeerCounters → PeerCounters) : (st.modify q f).entry q' = st.entry q' := by
  simp [entry_modify, h]

/-- The counters of one topic of a peer after they change: that topic alone. -/
theorem updateTopic_topics (pc : PeerCounters) (t t' : String)
    (f : TopicCounters → TopicCounters) :
    (pc.updateTopic t f).topics t' = if t' = t then f (pc.topics t) else pc.topics t' := by
  simp [PeerCounters.updateTopic, PeerCounters.setTopic]

/-- A change of the counters of one topic keeps the counters of the peer as a whole. -/
theorem updateTopic_global (pc : PeerCounters) (t : String) (f : TopicCounters → TopicCounters) :
    (pc.updateTopic t f).appSpecific = pc.appSpecific ∧
      (pc.updateTopic t f).ipColocated = pc.ipColocated ∧
      (pc.updateTopic t f).behaviourPenalty = pc.behaviourPenalty :=
  ⟨rfl, rfl, rfl⟩

/-- A change by the parameters of a configured topic is the change of those parameters. -/
theorem onTopic_of_lookup {params : ScoreParams} {t : String} {tp : TopicScoreParams}
    (h : params.topics.lookup t = some tp) (f : TopicScoreParams → TopicCounters → TopicCounters) :
    params.onTopic t f = f tp := by
  funext tc
  simp [ScoreParams.onTopic, h]

section Events

variable (params : ScoreParams) (now : Nat) (st : ScoreState) (q : PeerId) (t : String)

/-- An event changes the entry of its own peer only. -/
theorem apply_entry_ne (ev : ScoreEvent) {q' : PeerId} (h : q' ≠ q) :
    (st.apply params now (q, ev)).entry q' = st.entry q' := by
  have hs : ∀ (st' : ScoreState), st'.peers = st.peers → st'.entry q' = st.entry q' :=
    fun st' e => by simp [ScoreState.entry, e]
  cases ev with
  | graft t => exact entry_modify_ne _ h _
  | prune t => exact entry_modify_ne _ h _
  | firstDelivery t id r =>
    cases r with
    | accept => simp only [ScoreState.apply]; rw [entry_modify_ne _ h]; exact hs _ rfl
    | ignore r => exact hs _ rfl
    | reject r => simp only [ScoreState.apply]; rw [entry_modify_ne _ h]; exact hs _ rfl
  | duplicate t id =>
    simp only [ScoreState.apply]
    split
    · split
      · rw [entry_modify_ne _ h]; exact hs _ rfl
      · rfl
    · rfl
  | graftInBackoff t => exact entry_modify_ne _ h _
  | extensionsAfterFirst => exact entry_modify_ne _ h _
  | unrequestedPartial => exact entry_modify_ne _ h _
  | partialDelivery t r =>
    cases r with
    | accept => exact entry_modify_ne _ h _
    | ignore r => rfl
    | reject r => exact entry_modify_ne _ h _

/-- `P₁`: a GRAFT records the time when the peer joins the mesh of the topic, and nothing else. -/
theorem apply_graft :
    ((st.apply params now (q, .graft t)).entry q).counters =
      (st.entry q).counters.updateTopic t fun tc => { tc with graftedAt := some now } := by
  simp [ScoreState.apply, entry_modify, TopicCounters.graft]

/-- `P₃b`: a PRUNE in a configured topic adds `P₃` to the penalty, and leaves the mesh. -/
theorem apply_prune {tp : TopicScoreParams} (h : params.topics.lookup t = some tp) :
    ((st.apply params now (q, .prune t)).entry q).counters =
      (st.entry q).counters.updateTopic t fun tc =>
        { tc with graftedAt := none, meshFailurePenalty := tc.meshFailurePenalty + tp.p3 now tc }
    := by
  simp [ScoreState.apply, entry_modify, h, TopicScoreParams.prune]

/-- `P₂`, and `P₃` for a mesh peer: a first delivery of a valid message in a configured topic. -/
theorem apply_firstDelivery_accept {tp : TopicScoreParams} (h : params.topics.lookup t = some tp)
    (id : MessageId) :
    ((st.apply params now (q, .firstDelivery t id .accept)).entry q).counters =
      (st.entry q).counters.updateTopic t tp.firstDelivery := by
  simp only [ScoreState.apply, entry_modify, ↓reduceIte, onTopic_of_lookup h]
  rfl

/-- `P₄`: a message that fails validation adds one to the invalid messages of its topic. -/
theorem apply_firstDelivery_reject (id : MessageId) (reason : String) :
    ((st.apply params now (q, .firstDelivery t id (.reject reason))).entry q).counters =
      (st.entry q).counters.updateTopic t fun tc =>
        { tc with invalidMessageDeliveries := tc.invalidMessageDeliveries + 1 } := by
  simp only [ScoreState.apply, entry_modify, ↓reduceIte]
  simp [ScoreState.entry, TopicCounters.invalidDelivery]

/-- An ignored message changes no counter. -/
theorem apply_firstDelivery_ignore (id : MessageId) (reason : String) (q' : PeerId) :
    (st.apply params now (q, .firstDelivery t id (.ignore reason))).entry q' = st.entry q' := by
  simp [ScoreState.apply, ScoreState.entry]

/-- `P₃`: a near-first delivery by a mesh peer in a configured topic counts once. -/
theorem apply_duplicate_near {tp : TopicScoreParams} (h : params.topics.lookup t = some tp)
    {id : MessageId} {d : DeliveryRecord} (hd : st.deliveries.lookup id = some d)
    (hn : st.nearFirst params now q t d = true) :
    ((st.apply params now (q, .duplicate t id)).entry q).counters =
      (st.entry q).counters.updateTopic t tp.meshDelivery := by
  simp only [ScoreState.apply, hd, hn, ↓reduceIte, entry_modify, onTopic_of_lookup h]
  rfl

/-- A repeated delivery that is not near-first, or of no recorded message, counts nothing. -/
theorem apply_duplicate_other {id : MessageId}
    (hn : ∀ d, st.deliveries.lookup id = some d → st.nearFirst params now q t d = false)
    (q' : PeerId) : (st.apply params now (q, .duplicate t id)).entry q' = st.entry q' := by
  simp only [ScoreState.apply]
  split
  · rename_i d hd
    simp [hn d hd]
  · rfl

/-- `P₇`: a GRAFT within the backoff adds one to the behaviour penalty, and nothing else. -/
theorem apply_graftInBackoff :
    ((st.apply params now (q, .graftInBackoff t)).entry q).counters =
      { (st.entry q).counters with
        behaviourPenalty := (st.entry q).counters.behaviourPenalty + 1 } := by
  simp [ScoreState.apply, entry_modify, PeerCounters.penalize]

/-- `P₇`: extensions after the first RPC add one to the behaviour penalty, and nothing else. -/
theorem apply_extensionsAfterFirst :
    ((st.apply params now (q, .extensionsAfterFirst)).entry q).counters =
      { (st.entry q).counters with
        behaviourPenalty := (st.entry q).counters.behaviourPenalty + 1 } := by
  simp [ScoreState.apply, entry_modify, PeerCounters.penalize]

/-- `P₇`: unrequested partial message data adds one to the behaviour penalty, and nothing else. -/
theorem apply_unrequestedPartial :
    ((st.apply params now (q, .unrequestedPartial)).entry q).counters =
      { (st.entry q).counters with
        behaviourPenalty := (st.entry q).counters.behaviourPenalty + 1 } := by
  simp [ScoreState.apply, entry_modify, PeerCounters.penalize]

/-- Accepted parts of a topic change the counters of every peer as a first delivery there does. -/
theorem apply_partialDelivery_accept (id : MessageId) (q' : PeerId) :
    ((st.apply params now (q, .partialDelivery t .accept)).entry q').counters =
      ((st.apply params now (q, .firstDelivery t id .accept)).entry q').counters := by
  by_cases h : q' = q
  · subst h
    simp only [ScoreState.apply, entry_modify, ↓reduceIte]
    rfl
  · rw [apply_entry_ne params now st q _ h, apply_entry_ne params now st q _ h]

/-- `P₄`: rejected parts of a topic add one to the invalid messages of that topic. -/
theorem apply_partialDelivery_reject (reason : String) :
    ((st.apply params now (q, .partialDelivery t (.reject reason))).entry q).counters =
      (st.entry q).counters.updateTopic t fun tc =>
        { tc with invalidMessageDeliveries := tc.invalidMessageDeliveries + 1 } := by
  simp only [ScoreState.apply, entry_modify, ↓reduceIte]
  simp [ScoreState.entry, TopicCounters.invalidDelivery]

/-- Ignored parts change no counter. -/
theorem apply_partialDelivery_ignore (reason : String) (q' : PeerId) :
    (st.apply params now (q, .partialDelivery t (.ignore reason))).entry q' = st.entry q' := by
  simp [ScoreState.apply, ScoreState.entry]

/-- No event lowers the behaviour penalty of any peer. -/
theorem apply_behaviourPenalty_le (ev : PeerId × ScoreEvent) (q' : PeerId) :
    (st.entry q').counters.behaviourPenalty ≤
      ((st.apply params now ev).entry q').counters.behaviourPenalty := by
  obtain ⟨q, ev⟩ := ev
  by_cases h : q' = q
  · subst h
    have hs : ∀ (st' : ScoreState), st'.peers = st.peers → st'.entry q' = st.entry q' :=
      fun st' e => by simp [ScoreState.entry, e]
    cases ev with
    | graft t => rw [apply_graft]; exact le_refl _
    | prune t =>
      simp only [ScoreState.apply, entry_modify, ↓reduceIte]
      exact le_refl _
    | firstDelivery t id r =>
      cases r with
      | accept =>
        simp only [ScoreState.apply, entry_modify, ↓reduceIte]
        rw [hs _ rfl]; exact le_refl _
      | ignore r => rw [apply_firstDelivery_ignore]
      | reject r => rw [apply_firstDelivery_reject]; exact le_refl _
    | duplicate t id =>
      simp only [ScoreState.apply]
      split
      · split
        · simp only [entry_modify, ↓reduceIte]
          rw [hs _ rfl]; exact le_refl _
        · exact le_refl _
      · exact le_refl _
    | graftInBackoff t =>
      rw [apply_graftInBackoff]
      exact le_add_of_nonneg_right zero_le_one
    | extensionsAfterFirst =>
      rw [apply_extensionsAfterFirst]
      exact le_add_of_nonneg_right zero_le_one
    | unrequestedPartial =>
      rw [apply_unrequestedPartial]
      exact le_add_of_nonneg_right zero_le_one
    | partialDelivery t r =>
      cases r with
      | accept => simp only [ScoreState.apply, entry_modify, ↓reduceIte]; exact le_refl _
      | ignore r => exact le_refl _
      | reject r => simp only [ScoreState.apply, entry_modify, ↓reduceIte]; exact le_refl _
  · rw [apply_entry_ne params now st q ev h]

end Events

/-- Applying events in order never lowers the behaviour penalty of a peer. -/
theorem foldl_behaviourPenalty_le (params : ScoreParams) (now : Nat)
    (evs : List (PeerId × ScoreEvent)) (st : ScoreState) (q : PeerId) :
    (st.entry q).counters.behaviourPenalty ≤
      ((evs.foldl (·.apply params now) st).entry q).counters.behaviourPenalty := by
  induction evs generalizing st with
  | nil => exact le_refl _
  | cons e evs ih => exact le_trans (apply_behaviourPenalty_le params now st e q) (ih _)

/-- An event that adds one to the behaviour penalty of its peer adds at least one among events. -/
private theorem foldl_penalty (params : ScoreParams) (now : Nat)
    {evs : List (PeerId × ScoreEvent)} {q : PeerId} {ev : ScoreEvent} (h : (q, ev) ∈ evs)
    (hev : ∀ st : ScoreState, ((st.apply params now (q, ev)).entry q).counters.behaviourPenalty =
      (st.entry q).counters.behaviourPenalty + 1)
    (st : ScoreState) :
    (st.entry q).counters.behaviourPenalty + 1 ≤
      ((evs.foldl (·.apply params now) st).entry q).counters.behaviourPenalty := by
  obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.1 h
  rw [List.foldl_append, List.foldl_cons]
  refine le_trans ?_ (foldl_behaviourPenalty_le params now l2 _ q)
  rw [hev]
  exact add_le_add_left (foldl_behaviourPenalty_le params now l1 st q) 1

/-- An early GRAFT among events adds at least one to the behaviour penalty of its peer. -/
theorem foldl_graftInBackoff (params : ScoreParams) (now : Nat)
    {evs : List (PeerId × ScoreEvent)} {q : PeerId} {t : String}
    (h : (q, .graftInBackoff t) ∈ evs) (st : ScoreState) :
    (st.entry q).counters.behaviourPenalty + 1 ≤
      ((evs.foldl (·.apply params now) st).entry q).counters.behaviourPenalty :=
  foldl_penalty params now h (fun st => by rw [apply_graftInBackoff]) st

/-- The promises of a step change no counter. -/
theorem promise_entry (c : ScoringChoices) (pick : PromisePick) (now : Nat) (out : RouterOutput)
    (st : ScoreState) (q : PeerId) : (st.promise c pick now out).entry q = st.entry q := rfl

/-- `P₇`: the score of an RPC with an early GRAFT adds at least one to the sender's penalty. -/
theorem afterStep_receiveRpc_graft_penalty
    -- The choices of the score, and the promises that it tracks.
    (c : ScoringChoices) (pick : PromisePick)
    -- The parameters and choices of the router, and its two backoffs in milliseconds.
    (p : GossipsubParameters) (cc : ClientChoices) (backoffMs pruneBackoffMs : Nat)
    -- The standing of each peer, the message ID and the validation.
    (standing : PeerId → Standing) (msgId : Message → MessageId)
    (validate : Message → ValidationResult)
    -- The time, the sender, its RPC, and the states of the router and of the score.
    (now : Nat) (src : PeerId) (rpc : Rpc)
    (s : RouterState) (st : ScoreState)
    -- The RPC carries a GRAFT `g`.
    {g : Graft} (hg : g ∈ rpc.control.graft)
    -- The sender is not below the graylist threshold.
    (hl : (standing src).belowGraylist = false)
    -- The sender is not an explicit peer.
    (hx : src ∉ s.explicit)
    -- The node has joined the topic of the GRAFT.
    (ht : g.topicId ∈ s.topics)
    -- The backoff of the sender on that topic ends after `now`.
    (hb : now < backoffEnd s.backoff g.topicId src) :
    -- The behaviour penalty of the sender grows by at least one.
    (st.entry src).counters.behaviourPenalty + 1 ≤
      ((st.afterStep c pick now
        (receiveRpc p cc backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).2).entry src).counters.behaviourPenalty := by
  unfold ScoreState.afterStep
  rw [promise_entry]
  exact foldl_graftInBackoff c.scoreParams now (Router.receiveRpc_graft_penalty p cc backoffMs
    pruneBackoffMs standing msgId validate now src rpc s hg hl hx ht hb) st

/-- `P₇`: the score of an RPC with extensions after the first adds at least one to the penalty. -/
theorem afterStep_receiveRpc_extensions_penalty
    -- The choices of the score, and the promises that it tracks.
    (c : ScoringChoices) (pick : PromisePick)
    -- The parameters and choices of the router, and its two backoffs in milliseconds.
    (p : GossipsubParameters) (cc : ClientChoices) (backoffMs pruneBackoffMs : Nat)
    -- The standing of each peer, the message ID and the validation.
    (standing : PeerId → Standing) (msgId : Message → MessageId)
    (validate : Message → ValidationResult)
    -- The time, the sender, its RPC, and the states of the router and of the score.
    (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState) (st : ScoreState)
    -- The router reads the RPC: the sender is explicit or not graylisted.
    (hn : ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- The first RPC of the sender came before.
    (hk : (s.peerExtensions.lookup src).isSome)
    -- The RPC carries extensions.
    (he : rpc.control.extensions.isSome) :
    -- The behaviour penalty of the sender grows by at least one.
    (st.entry src).counters.behaviourPenalty + 1 ≤
      ((st.afterStep c pick now
        (receiveRpc p cc backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).2).entry src).counters.behaviourPenalty := by
  unfold ScoreState.afterStep
  rw [promise_entry]
  have h := Router.receiveRpc_filter_extensionsAfterFirst p cc backoffMs pruneBackoffMs standing
    msgId validate now src rpc s
  simp only [hn, hk, he, not_false_eq_true, and_self, ↓reduceIte] at h
  have hm : (src, ScoreEvent.extensionsAfterFirst) ∈
      (receiveRpc p cc backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events :=
    (List.mem_filter.1 (h ▸ List.mem_singleton_self _)).1
  exact foldl_penalty c.scoreParams now hm
    (fun st => by rw [apply_extensionsAfterFirst]) st

/-- `P₇`: the score of an RPC with unrequested partial message data adds one to the penalty. -/
theorem afterStep_receiveRpc_partial_penalty
    -- The choices of the score, and the promises that it tracks.
    (c : ScoringChoices) (pick : PromisePick)
    -- The parameters and choices of the router, and its two backoffs in milliseconds.
    (p : GossipsubParameters) (cc : ClientChoices) (backoffMs pruneBackoffMs : Nat)
    -- The standing of each peer, the message ID and the validation.
    (standing : PeerId → Standing) (msgId : Message → MessageId)
    (validate : Message → ValidationResult)
    -- The time, the sender, its RPC, and the states of the router and of the score.
    (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState) (st : ScoreState)
    -- The router reads the RPC: the sender is explicit or not graylisted.
    (hn : ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- The first RPC of the sender, this one or an earlier one, advertised the extension.
    (ha : ∃ e, (receiveRpc p cc backoffMs pruneBackoffMs standing msgId validate now src rpc
      s).1.peerExtensions.lookup src = some (some e) ∧ e.partialMessages = true)
    -- The RPC carries a partial message.
    {x : PartialMessagesExtension} (hx : rpc.partialMessage = some x)
    -- That partial message holds encoded data, not only metadata.
    (hd : x.partialMessage.isSome = true)
    -- This node neither asks for partial messages on its topic nor keeps it in grace.
    (hr : ∀ t, x.topic? = some t → t ∉ cc.partialRequests ∧ t ∉ cc.partialGrace) :
    -- The behaviour penalty of the sender grows by at least one.
    (st.entry src).counters.behaviourPenalty + 1 ≤
      ((st.afterStep c pick now
        (receiveRpc p cc backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).2).entry src).counters.behaviourPenalty := by
  unfold ScoreState.afterStep
  rw [promise_entry]
  have h := Router.receiveRpc_filter_unrequestedPartial p cc backoffMs pruneBackoffMs standing
    msgId validate now src rpc s
  rw [ite_eq_left ⟨hn, ha, x, hx, hd, hr⟩] at h
  have hm : (src, ScoreEvent.unrequestedPartial) ∈
      (receiveRpc p cc backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events :=
    (List.mem_filter.1 (h ▸ List.mem_singleton_self _)).1
  exact foldl_penalty c.scoreParams now hm
    (fun st => by rw [apply_unrequestedPartial]) st

/-- A broken promise never lowers the behaviour penalty of any peer. -/
theorem breakPromises_le (now : Nat) (st : ScoreState) (q : PeerId) :
    (st.entry q).counters.behaviourPenalty ≤
      ((st.breakPromises now).entry q).counters.behaviourPenalty := by
  unfold ScoreState.breakPromises
  generalize st.promises.filter (·.2.2 < now) = l
  have base : ((({ st with promises := st.promises.filter fun e => !(e.2.2 < now) } :
      ScoreState)).entry q) = st.entry q := rfl
  rw [← base]
  generalize ({ st with promises := st.promises.filter fun e => !(e.2.2 < now) } : ScoreState) = st'
  induction l generalizing st' with
  | nil => exact le_refl _
  | cons e l ih =>
    refine le_trans ?_ (ih _)
    rw [entry_modify]
    split
    · subst_vars
      exact le_add_of_nonneg_right zero_le_one
    · exact le_refl _

/-- `P₇`: a promise past its deadline adds at least one to the behaviour penalty of its peer. -/
theorem breakPromises_penalty (now : Nat) (st : ScoreState) {q : PeerId} {id : MessageId}
    {deadline : Nat} (h : (q, id, deadline) ∈ st.promises) (hd : deadline < now) :
    (st.entry q).counters.behaviourPenalty + 1 ≤
      ((st.breakPromises now).entry q).counters.behaviourPenalty := by
  unfold ScoreState.breakPromises
  have hm : (q, id, deadline) ∈ st.promises.filter (·.2.2 < now) :=
    List.mem_filter.2 ⟨h, by simpa using hd⟩
  generalize st.promises.filter (·.2.2 < now) = l at hm
  have base : ((({ st with promises := st.promises.filter fun e => !(e.2.2 < now) } :
      ScoreState)).entry q) = st.entry q := rfl
  rw [← base]
  generalize ({ st with promises := st.promises.filter fun e => !(e.2.2 < now) } : ScoreState) = st'
  have mono : ∀ (l : List (PeerId × MessageId × Nat)) (s : ScoreState),
      (s.entry q).counters.behaviourPenalty ≤
        ((l.foldl (fun st e => st.modify e.1 (·.penalize)) s).entry q).counters.behaviourPenalty
    := by
    intro l
    induction l with
    | nil => exact fun _ => le_refl _
    | cons e l ih =>
      intro s
      refine le_trans ?_ (ih _)
      rw [entry_modify]
      split
      · subst_vars
        exact le_add_of_nonneg_right zero_le_one
      · exact le_refl _
  obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.1 hm
  rw [List.foldl_append, List.foldl_cons]
  refine le_trans ?_ (mono l2 _)
  rw [entry_modify]
  simp only [↓reduceIte, PeerCounters.penalize]
  exact add_le_add_left (mono l1 st') 1

/-- Penalizing the peers of a list of promises adds one per promise of each peer. -/
theorem foldl_penalize (l : List (PeerId × MessageId × Nat)) (s : ScoreState) (q : PeerId) :
    ((l.foldl (fun st e => st.modify e.1 (·.penalize)) s).entry q).counters.behaviourPenalty =
      (s.entry q).counters.behaviourPenalty + ((l.filter (·.1 == q)).length : Rat) := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl, ih, entry_modify]
    by_cases h : q = e.1
    · subst h
      simp [PeerCounters.penalize, List.filter]
      rw [add_assoc, add_comm (1 : Rat)]
    · have : (e.1 == q) = false := beq_false_of_ne (Ne.symm h)
      simp only [h, ↓reduceIte, List.filter, this]

/-- `P₇`: the broken promises add exactly one per promise of the peer past its deadline. -/
theorem breakPromises_count (now : Nat) (st : ScoreState) (q : PeerId) :
    ((st.breakPromises now).entry q).counters.behaviourPenalty =
      (st.entry q).counters.behaviourPenalty +
        ((st.promises.filter fun e => e.1 == q && decide (e.2.2 < now)).length : Rat) := by
  unfold ScoreState.breakPromises
  rw [foldl_penalize, List.filter_filter]
  rfl

/-- A step of the router adds one promise for each IWANT, on an ID that the IWANT asks for.

This needs a lawful choice, and an IWANT that asks for some ID of 20 bytes. -/
theorem promise_mem (c : ScoringChoices) {pick : PromisePick} (hp : pick.Lawful) (now : Nat)
    (out : RouterOutput) (st : ScoreState) {q : PeerId} {ctl : Control} {w : IWant}
    (hc : (q, ctl) ∈ out.control) (hw : w ∈ ctl.iwant)
    (hne : w.messageIds.filterMap MessageId.ofBytes? ≠ []) :
    ∃ id ∈ w.messageIds.filterMap MessageId.ofBytes?,
      (q, id, now + c.iwantFollowupMs) ∈ (st.promise c pick now out).promises := by
  obtain ⟨id, hid⟩ := Option.isSome_iff_exists.1 ((hp _).2 hne)
  refine ⟨id, (hp _).1 id hid, ?_⟩
  simp only [ScoreState.promise, List.mem_append, List.mem_flatMap, List.mem_filterMap]
  exact Or.inr ⟨(q, ctl), hc, w, hw, by simp [hid]⟩

/-- A first delivery of an ID fulfils every promise of that ID. -/
theorem apply_firstDelivery_promises (params : ScoreParams) (now : Nat) (st : ScoreState)
    (q : PeerId) (t : String) (id : MessageId) (r : ValidationResult) :
    ∀ e ∈ (st.apply params now (q, .firstDelivery t id r)).promises, e.2.1 ≠ id := by
  intro e he
  cases r <;> simp [ScoreState.apply, ScoreState.modify, ScoreState.setEntry] at he <;>
    exact fun h => by simp_all

/-- `P₆`: the peers on the IP address of a peer are the connected peers of the table there. -/
theorem countersWithColocation_ipColocated (st : ScoreState) (q : PeerId) {ip : ByteArray}
    (h : (st.entry q).ip = some ip) :
    (st.countersWithColocation q).ipColocated =
      (st.peers.filter fun e => e.2.expires.isNone && e.2.ip == some ip).length := by
  simp [ScoreState.countersWithColocation, h, ScoreState.peersOnIp]

/-- The counters of a peer are its stored ones, with the peers on its IP address from the table. -/
theorem countersWithColocation_eq (st : ScoreState) (q : PeerId) :
    st.countersWithColocation q =
      { (st.entry q).counters with ipColocated := (st.countersWithColocation q).ipColocated } :=
  rfl

/-- A disconnection keeps the counters of the peer, until `RetainScore` from now. -/
theorem disconnect_entry (c : ScoringChoices) (now : Nat) (q : PeerId) (st : ScoreState) :
    (st.disconnect c now q).entry q =
      { st.entry q with ip := none, expires := some (now + c.retainScoreMs) } := by
  simp [ScoreState.disconnect, entry_setEntry]

/-- A peer that connects before its kept counters go gets them back. -/
theorem connect_retained (now : Nat) (q : PeerId) (ip : ByteArray) (st : ScoreState) {t : Nat}
    (he : (st.entry q).expires = some t) (h : now < t) :
    ((st.connect now q ip).entry q).counters = (st.entry q).counters := by
  simp [ScoreState.connect, entry_setEntry, he, h]

/-- A peer that connects once its kept counters have gone starts from the default counters. -/
theorem connect_expired (now : Nat) (q : PeerId) (ip : ByteArray) (st : ScoreState) {t : Nat}
    (he : (st.entry q).expires = some t) (h : t ≤ now) :
    ((st.connect now q ip).entry q).counters = {} := by
  simp [ScoreState.connect, entry_setEntry, he, Nat.not_lt.2 h]

/-- A connected peer keeps its counters when it connects again, with its new address. -/
theorem connect_connected (now : Nat) (q : PeerId) (ip : ByteArray) (st : ScoreState)
    (he : (st.entry q).expires = none) :
    (st.connect now q ip).entry q = { counters := (st.entry q).counters, ip := some ip } := by
  simp [ScoreState.connect, entry_setEntry, he]

/-- A peer that reconnects within `RetainScore` of its disconnection gets its counters back. -/
theorem connect_disconnect (c : ScoringChoices) (q : PeerId) (ip : ByteArray) (st : ScoreState)
    {t₀ t₁ : Nat} (h : t₁ < t₀ + c.retainScoreMs) :
    (((st.disconnect c t₀ q).connect t₁ q ip).entry q).counters = (st.entry q).counters := by
  rw [connect_retained t₁ q ip _ (by rw [disconnect_entry]) h, disconnect_entry]

/-- Looking a key up after the entries are filtered and their values changed. -/
private theorem lookup_filter_map {β : Type} (l : List (PeerId × β))
    (keep : PeerId × β → Bool) (f : β → β) (q : PeerId) (b : β) (hl : l.lookup q = some b)
    (hk : keep (q, b) = true) :
    ((l.filter keep).map fun e => (e.1, f e.2)).lookup q = some (f b) := by
  induction l with
  | nil => simp at hl
  | cons x l ih =>
    obtain ⟨a, v⟩ := x
    by_cases hq : q = a
    · subst hq
      simp only [List.lookup, beq_self_eq_true] at hl
      cases hl
      simp [hk]
    · have hne : (q == a) = false := by simpa using hq
      simp only [List.lookup, hne] at hl
      by_cases hv : keep (a, v) = true
      · simp [List.filter, hv, List.lookup, hne, ih hl]
      · simp [List.filter, hv, ih hl]

/-- A decay leaves the default counters as they are. -/
theorem decay_default (params : ScoreParams) : params.decay ({} : PeerCounters) = {} := by
  have h0 : ∀ f z : Rat, decayCounter f z 0 = 0 := by
    intro f z
    simp [decayCounter]
  simp only [ScoreParams.decay, h0]
  congr 1
  funext t
  split
  · simp [TopicScoreParams.decay, h0]
  · rfl

/-- A decay keeps the counters of a peer still remembered, each counter decayed. -/
theorem decay_entry (c : ScoringChoices) (now : Nat) (st : ScoreState) {q : PeerId}
    (h : (st.entry q).expires.all (now < ·) = true) :
    (st.decay c now).entry q =
      { st.entry q with counters := c.scoreParams.decay (st.entry q).counters } := by
  unfold ScoreState.entry at h ⊢
  cases hl : st.peers.lookup q with
  | none =>
    have : ∀ (keep : PeerId × PeerEntry → Bool), ((st.peers.filter keep).map fun e =>
        (e.1, { e.2 with counters := c.scoreParams.decay e.2.counters })).lookup q = none := by
      intro keep
      rw [List.lookup_eq_none_iff]
      intro x hx
      simp only [List.mem_map, List.mem_filter] at hx
      obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hx
      rw [List.lookup_eq_none_iff] at hl
      exact hl y hy
    simp only [ScoreState.decay, ScoreState.entry, this, Option.getD_none]
    exact congrArg (fun pc => ({ counters := pc } : PeerEntry)) (decay_default c.scoreParams).symm
  | some b =>
    simp only [hl, Option.getD_some] at h ⊢
    simp only [ScoreState.decay, ScoreState.entry]
    rw [lookup_filter_map st.peers _
      (fun e => { e with counters := c.scoreParams.decay e.counters }) q b hl (by simp [hl, h])]
    rfl

/-- A decay forgets a peer disconnected for `RetainScore` or longer, and its promises. -/
theorem decay_expired (c : ScoringChoices) (now : Nat) (st : ScoreState) {q : PeerId} {t : Nat}
    (he : (st.entry q).expires = some t) (h : t ≤ now) :
    (st.decay c now).entry q = {} ∧ ∀ e ∈ (st.decay c now).promises, e.1 ≠ q := by
  have hk : ((st.entry q).expires.all (now < ·)) = false := by simp [he, h]
  refine ⟨?_, fun e he' hq => ?_⟩
  · have : ((st.peers.filter fun e => (st.entry e.1).expires.all (now < ·)).map fun e =>
        (e.1, { e.2 with counters := c.scoreParams.decay e.2.counters })).lookup q = none := by
      rw [List.lookup_eq_none_iff]
      intro x hx
      simp only [List.mem_map, List.mem_filter] at hx
      obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hx
      by_cases hyq : q = y.1
      · rw [← hyq, hk] at hy; exact absurd hy Bool.false_ne_true
      · simpa using hyq
    simp only [ScoreState.decay, ScoreState.entry] at this ⊢
    simp [this]
  · simp only [ScoreState.decay, List.mem_filter] at he'
    rw [hq, hk] at he'
    exact Bool.false_ne_true he'.2

/-- `P₇`: in the scored router, an early GRAFT raises the behaviour penalty of its sender. -/
theorem scored_receiveRpc_graft_penalty
    -- The parameters and choices of the router.
    (p : GossipsubParameters) (cc : ClientChoices)
    -- The choices of the score, the promises that it tracks, and the two backoffs of the router.
    (c : ScoringChoices) (pick : PromisePick) (backoffMs pruneBackoffMs : Nat)
    -- The message ID, the validation and the time.
    (msgId : Message → MessageId) (validate : Message → ValidationResult) (now : Nat)
    -- The sender, its RPC, and the scored router.
    (src : PeerId) (rpc : Rpc) (r : ScoredRouter)
    -- The RPC carries a GRAFT `g`.
    {g : Graft} (hg : g ∈ rpc.control.graft)
    -- The sender scores at least the graylist threshold, so the router reads its RPC.
    (hl : c.thresholds.graylist ≤ c.scoreOf now r.scoreState src)
    -- The sender is not an explicit peer.
    (hx : src ∉ r.router.explicit)
    -- The node has joined the topic of the GRAFT.
    (ht : g.topicId ∈ r.router.topics)
    -- The backoff of the sender on that topic ends after `now`.
    (hb : now < backoffEnd r.router.backoff g.topicId src) :
    -- The behaviour penalty of the sender grows by at least one.
    (r.scoreState.entry src).counters.behaviourPenalty + 1 ≤
      ((r.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate now src
        rpc).1.scoreState.entry src).counters.behaviourPenalty := by
  have hs : (c.standing now r.scoreState src).belowGraylist = false := by
    simp [ScoringChoices.standing, ScoreThresholds.standing, hl]
  exact afterStep_receiveRpc_graft_penalty c pick p cc backoffMs pruneBackoffMs _ msgId validate
    now src rpc r.router r.scoreState hg hs hx ht hb

/-- `P₇`: in the scored router, extensions after the first RPC raise the penalty of the sender. -/
theorem scored_receiveRpc_extensions_penalty
    -- The parameters and choices of the router.
    (p : GossipsubParameters) (cc : ClientChoices)
    -- The choices of the score, the promises that it tracks, and the two backoffs of the router.
    (c : ScoringChoices) (pick : PromisePick) (backoffMs pruneBackoffMs : Nat)
    -- The message ID, the validation and the time.
    (msgId : Message → MessageId) (validate : Message → ValidationResult) (now : Nat)
    -- The sender, its RPC, and the scored router.
    (src : PeerId) (rpc : Rpc) (r : ScoredRouter)
    -- The router reads the RPC: the sender scores at least the graylist threshold, or is explicit.
    (hl : c.thresholds.graylist ≤ c.scoreOf now r.scoreState src ∨ src ∈ r.router.explicit)
    -- The first RPC of the sender came before.
    (hk : (r.router.peerExtensions.lookup src).isSome)
    -- The RPC carries extensions.
    (he : rpc.control.extensions.isSome) :
    -- The behaviour penalty of the sender grows by at least one.
    (r.scoreState.entry src).counters.behaviourPenalty + 1 ≤
      ((r.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate now src
        rpc).1.scoreState.entry src).counters.behaviourPenalty := by
  have hn : ¬((c.standing now r.scoreState src).belowGraylist = true ∧
      src ∉ r.router.explicit) := by
    rcases hl with hl | hl
    · simp [ScoringChoices.standing, ScoreThresholds.standing, hl]
    · simp [hl]
  exact afterStep_receiveRpc_extensions_penalty c pick p cc backoffMs pruneBackoffMs _ msgId
    validate now src rpc r.router r.scoreState hn hk he

/-- `P₇`: in the scored router, unrequested partial message data raises the sender's penalty. -/
theorem scored_receiveRpc_partial_penalty
    -- The parameters and choices of the router.
    (p : GossipsubParameters) (cc : ClientChoices)
    -- The choices of the score, the promises that it tracks, and the two backoffs of the router.
    (c : ScoringChoices) (pick : PromisePick) (backoffMs pruneBackoffMs : Nat)
    -- The message ID, the validation and the time.
    (msgId : Message → MessageId) (validate : Message → ValidationResult) (now : Nat)
    -- The sender, its RPC, and the scored router.
    (src : PeerId) (rpc : Rpc) (r : ScoredRouter)
    -- The router reads the RPC: the sender scores at least the graylist threshold, or is explicit.
    (hl : c.thresholds.graylist ≤ c.scoreOf now r.scoreState src ∨ src ∈ r.router.explicit)
    -- The first RPC of the sender, this one or an earlier one, advertised the extension.
    (ha : ∃ e, (receiveRpc p cc backoffMs pruneBackoffMs (c.standing now r.scoreState) msgId
      validate now src rpc r.router).1.peerExtensions.lookup src = some (some e) ∧
        e.partialMessages = true)
    -- The RPC carries a partial message.
    {x : PartialMessagesExtension} (hx : rpc.partialMessage = some x)
    -- That partial message holds encoded data, not only metadata.
    (hd : x.partialMessage.isSome = true)
    -- This node neither asks for partial messages on its topic nor keeps it in grace.
    (hr : ∀ t, x.topic? = some t → t ∉ cc.partialRequests ∧ t ∉ cc.partialGrace) :
    -- The behaviour penalty of the sender grows by at least one.
    (r.scoreState.entry src).counters.behaviourPenalty + 1 ≤
      ((r.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate now src
        rpc).1.scoreState.entry src).counters.behaviourPenalty := by
  have hn : ¬((c.standing now r.scoreState src).belowGraylist = true ∧
      src ∉ r.router.explicit) := by
    rcases hl with hl | hl
    · simp [ScoringChoices.standing, ScoreThresholds.standing, hl]
    · simp [hl]
  exact afterStep_receiveRpc_partial_penalty c pick p cc backoffMs pruneBackoffMs _ msgId
    validate now src rpc r.router r.scoreState hn ha hx hd hr

/-- The scored heartbeat runs the heartbeat with the order and standing of the score. -/
theorem scored_heartbeat_eq
    -- The parameters and choices of the router and of the score.
    (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    -- The promises that the score tracks, the choice of peers, the time and the scored router.
    (pick : PromisePick) (sel : Select) (now : Nat) (r : ScoredRouter) :
    -- The scored heartbeat gives the state and the output below.
    r.heartbeat p cc c pick sel now =
      -- The router is the one after a heartbeat with the order and standing of the score.
      ({ router := (heartbeat p cc sel (c.rank now r.scoreState) (c.standing now r.scoreState) now
            r.router).1
         -- The score applies the events of that heartbeat, then breaks the overdue promises.
         scoreState := (r.scoreState.afterStep c pick now
           (heartbeat p cc sel (c.rank now r.scoreState)
            (c.standing now r.scoreState) now r.router).2).breakPromises now },
        -- The output is the one of that heartbeat.
        (heartbeat p cc sel (c.rank now r.scoreState)
          (c.standing now r.scoreState) now r.router).2) :=
  rfl

/-- The scored join and publish run the router with the standing of the score. -/
theorem scored_join_publish_eq (p : GossipsubParameters) (cc : ClientChoices)
    (c : ScoringChoices) (pick : PromisePick) (sel : Select) (msgId : Message → MessageId)
    (now : Nat) (topic : String) (m : Message) (r : ScoredRouter) :
    (r.join p c pick sel now topic).2 =
        (join p sel (c.standing now r.scoreState) now topic r.router).2 ∧
      (r.publish p cc c sel msgId now m).2 =
        (publish p cc sel (c.standing now r.scoreState) msgId now m r.router).2 :=
  ⟨rfl, rfl⟩

/-- The scored router reads, for each peer, the standing of its score. -/
theorem scored_receiveRpc_eq
    -- The parameters and choices of the router.
    (p : GossipsubParameters) (cc : ClientChoices)
    -- The choices of the score, the promises that it tracks, and the two backoffs of the router.
    (c : ScoringChoices) (pick : PromisePick) (backoffMs pruneBackoffMs : Nat)
    -- The message ID, the validation and the time.
    (msgId : Message → MessageId) (validate : Message → ValidationResult) (now : Nat)
    -- The sender, its RPC, and the scored router.
    (src : PeerId) (rpc : Rpc) (r : ScoredRouter) :
    -- The router after the RPC is the one that the router reaches with the standing of the score.
    (r.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate now src rpc).1.router =
        (receiveRpc p cc backoffMs pruneBackoffMs
          (c.standing now r.scoreState) msgId validate now src
          rpc r.router).1 ∧
      -- The output is the one of the unscored router with the standing of the score.
      (r.receiveRpc p cc c pick backoffMs pruneBackoffMs msgId validate now src rpc).2 =
        (receiveRpc p cc backoffMs pruneBackoffMs
          (c.standing now r.scoreState) msgId validate now src
          rpc r.router).2 :=
  ⟨rfl, rfl⟩


/-- Penalizing peers in a promise list without `q` leaves `q`'s entry unchanged. -/
private theorem entry_foldl_penalize_of_not_mem {q : PeerId} :
    ∀ (l : List (PeerId × MessageId × Nat)) (s : ScoreState),
      (∀ e ∈ l, e.1 ≠ q) →
      (l.foldl (fun st e => st.modify e.1 (·.penalize)) s).entry q = s.entry q := by
  intro l
  induction l with
  | nil => intro s _; rfl
  | cons e l ih =>
    intro s h
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem e hx))]
    exact entry_modify_ne s (Ne.symm (h e List.mem_cons_self)) _

/-- Penalizing peers never changes the promise list itself. -/
private theorem promises_foldl_penalize :
    ∀ (l : List (PeerId × MessageId × Nat)) (s : ScoreState),
      (l.foldl (fun st e => st.modify e.1 (·.penalize)) s).promises = s.promises := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons e l ih =>
    intro s
    simp only [List.foldl_cons]
    rw [ih]
    rfl

/-- Exact `RetainScore` retention boundary and post-expiry promise erasure.

Reconnecting at `t₁` after disconnecting at `t₀` keeps counters iff `t₁ < t₀ + c.retainScoreMs`.

Decaying at or after expiry erases the peer entry and its IWANT promises before `breakPromises`. -/
theorem disconnect_connect_and_decay_breakPromises
    -- The scoring choices, score state, peer, IP address, and disconnect/reconnect times.
    (c : ScoringChoices) (st : ScoreState) (q : PeerId) (ip : ByteArray) (t₀ t₁ : Nat) :
    -- Reconnecting keeps counters strictly before expiry and resets them at or after expiry.
    ((st.disconnect c t₀ q).connect t₁ q ip).entry q =
      { counters := if t₁ < t₀ + c.retainScoreMs then (st.entry q).counters else {},
        ip := some ip, expires := none } ∧
    -- After an expired decay, `breakPromises` leaves the peer entry default and promises absent.
    (t₀ + c.retainScoreMs ≤ t₁ →
      (((st.disconnect c t₀ q).decay c t₁).breakPromises t₁).entry q = {} ∧
      ∀ e ∈ (((st.disconnect c t₀ q).decay c t₁).breakPromises t₁).promises,
        e.1 ≠ q) := by
  have hd := disconnect_entry c t₀ q st
  constructor
  · unfold ScoreState.connect
    rw [entry_setEntry]
    simp only [↓reduceIte]
    by_cases h : t₁ < t₀ + c.retainScoreMs <;> simp [hd, h]
  · intro hexp
    have hdecay := decay_expired c t₁ (st.disconnect c t₀ q)
      (q := q) (t := t₀ + c.retainScoreMs) (by rw [hd]) hexp
    obtain ⟨hentry, hprom⟩ := hdecay
    unfold ScoreState.breakPromises
    constructor
    · rw [entry_foldl_penalize_of_not_mem _ _
        (fun e he => hprom e (List.mem_filter.1 he).1)]
      exact hentry
    · intro e he
      rw [promises_foldl_penalize] at he
      exact hprom e (List.mem_filter.1 he).1

end EthLib.Networking.Proofs.Gossip.Scoring
