module

public import EthLib.Networking.Proofs.Gossip.Heartbeat
public import EthLib.Networking.Proofs.Gossip.Membership

/-!
# Proofs: the gossipsub router along a run

A run is a list of calls that change the state of the router; each theorem says which it allows.

After an IDONTWANT within the cap, the peer gets no relayed message of its ID for the seen lifetime.

After an RPC forwards or delivers a message, a later RPC in that lifetime skips its ID.

Both hold along steps whose heartbeats come within that lifetime; the second allows disconnections.

Without a disconnection, the extensions recorded for a peer stay those of its first RPC.

From a start with one entry per peer, the record keeps one entry per peer.

Between two heartbeats, a peer gets IWANTs, asked IDs and answers only within the limits.

The limit of answers with a message also holds across heartbeats, while its ID counts as seen.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Steps

open EthLib.Networking.Gossip

open EthLib.Networking.Proofs.Gossip

/-- One step of the gossipsub router, as a map of its state, with any arguments.

A join, a publish and a heartbeat use a lawful choice. -/
inductive RouterStep : (RouterState → RouterState) → Prop where
  /-- A received RPC. -/
  | receive (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
      (standing : PeerId → Standing) (msgId : Message → MessageId)
      (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) :
      RouterStep fun r => (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
        rpc r).1
  /-- A join of a topic. -/
  | join (p : GossipsubParameters) (sel : Select) (standing : PeerId → Standing) (now : Nat)
      (topic : String) (hsel : sel.Lawful) :
      RouterStep fun r => (EthLib.Networking.Gossip.join p sel standing now topic r).1
  /-- A leave of a topic. -/
  | leave (c : ClientChoices) (now : Nat) (topic : String) :
      RouterStep fun r => (EthLib.Networking.Gossip.leave c now topic r).1
  /-- A publish of a message. -/
  | publish (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
      (standing : PeerId → Standing) (msgId : Message → MessageId) (now : Nat) (m : Message)
      (hsel : sel.Lawful) :
      RouterStep fun r => (EthLib.Networking.Gossip.publish p c sel standing msgId now m r).1
  /-- A heartbeat. -/
  | heartbeat (p : GossipsubParameters) (c : ClientChoices) (sel : Select) (rank : Rank)
      (standing : PeerId → Standing) (now : Nat) (hsel : sel.Lawful) :
      RouterStep fun r => (EthLib.Networking.Gossip.heartbeat p c sel rank standing now r).1

/-- One step keeps each mesh and each fanout free of a repeated peer.

It also keeps each peer listed at most once among the topics of the peers. -/
private theorem step_nodup {f : RouterState → RouterState} (hf : RouterStep f) {r : RouterState}
    (h : (∀ t, (peersOf r.mesh t).Nodup) ∧ (∀ t, (peersOf r.fanout t).Nodup) ∧
      (r.peerTopics.map (·.1)).Nodup) :
    (∀ t, (peersOf (f r).mesh t).Nodup) ∧ (∀ t, (peersOf (f r).fanout t).Nodup) ∧
      ((f r).peerTopics.map (·.1)).Nodup := by
  obtain ⟨hm, hn, hk⟩ := h
  cases hf with
  | receive p c b pb st mi v now src rpc =>
    dsimp only
    refine ⟨Router.receiveRpc_mesh_nodup p c b pb st mi v now src rpc r hm, ?_,
      Router.receiveRpc_peerTopics_nodup p c b pb st mi v now src rpc r hk⟩
    rw [Router.receiveRpc_fanout]
    exact hn
  | join p sel st now topic hsel =>
    dsimp only
    refine ⟨Membership.join_mesh_nodup p sel st now topic r hsel (hn topic)
      (Router.topicPeers_nodup hk topic) hm, Membership.join_fanout_nodup p sel st now topic r hn,
      ?_⟩
    rw [Membership.join_peerTopics]
    exact hk
  | leave c now topic =>
    dsimp only
    refine ⟨Membership.leave_mesh_nodup c now topic r hm, ?_, ?_⟩
    · rw [Membership.leave_fanout]
      exact hn
    · rw [Membership.leave_peerTopics]
      exact hk
  | publish p c sel st mi now m hsel =>
    dsimp only
    refine ⟨?_, Membership.publish_fanout_nodup p c sel st mi now r hsel
      (Router.topicPeers_nodup hk m.topic) hn, ?_⟩
    · rw [Membership.publish_mesh]
      exact hm
    · rw [Membership.publish_peerTopics]
      exact hk
  | heartbeat p c sel rank st now hsel =>
    dsimp only
    exact ⟨Heartbeat.heartbeat_mesh_nodup p c sel rank st now r hsel,
      Heartbeat.heartbeat_fanout_nodup p c sel rank st now r hsel hn, hk⟩

/-- Along a run, no mesh and no fanout holds a peer twice. -/
theorem steps_nodup (steps : List (RouterState → RouterState))
    -- Each step of the run must be a step of the router.
    (hsteps : ∀ f ∈ steps, RouterStep f) {s0 s : RouterState}
    -- At the start, no mesh holds a peer twice.
    (hm : ∀ t, (peersOf s0.mesh t).Nodup)
    -- At the start, no fanout holds a peer twice.
    (hf : ∀ t, (peersOf s0.fanout t).Nodup)
    -- The topics of the peers at the start must list each peer at most once.
    (hk : (s0.peerTopics.map (·.1)).Nodup)
    -- The state `s` is the one after the run from `s0`.
    (hs : s = steps.foldl (fun r f => f r) s0) :
    -- After the run, no mesh holds a peer twice.
    (∀ t, (peersOf s.mesh t).Nodup) ∧
      -- No fanout holds a peer twice.
      (∀ t, (peersOf s.fanout t).Nodup) ∧
      -- The topics of the peers list each peer at most once.
      (s.peerTopics.map (·.1)).Nodup ∧
      -- The peers that announced each topic appear once each.
      ∀ t, (topicPeers s t).Nodup := by
  have H := Router.foldl_inv steps (fun r : RouterState => (∀ t, (peersOf r.mesh t).Nodup) ∧
    (∀ t, (peersOf r.fanout t).Nodup) ∧ (r.peerTopics.map (·.1)).Nodup) (fun r f => f r)
    (fun r f hf' hr => step_nodup (hsteps f hf') hr) ⟨hm, hf, hk⟩
  rw [← hs] at H
  exact ⟨H.1, H.2.1, H.2.2, Router.topicPeers_nodup H.2.2⟩

/-- A run from a router with no mesh, no fanout and no topics of peers repeats no peer in a list.

That holds of each mesh, each fanout and the topics of the peers.

It also holds of the peers that announced each topic.

Each step of the run must be a step of the router. -/
theorem steps_nodup_of_empty (steps : List (RouterState → RouterState))
    (hsteps : ∀ f ∈ steps, RouterStep f) {s0 s : RouterState} (hm : s0.mesh = [])
    (hf : s0.fanout = []) (hk : s0.peerTopics = []) (hs : s = steps.foldl (fun r f => f r) s0) :
    (∀ t, (peersOf s.mesh t).Nodup) ∧ (∀ t, (peersOf s.fanout t).Nodup) ∧
      (s.peerTopics.map (·.1)).Nodup ∧ ∀ t, (topicPeers s t).Nodup :=
  steps_nodup steps hsteps (fun t => by simp [peersOf, hm]) (fun t => by simp [peersOf, hf])
    (by simp [hk]) hs

/-- A join after a run from a router with no mesh, no fanout and no topics of peers repeats no peer.

That holds of each mesh after the join.

Each step of the run must be a step of the router, and the join needs a lawful choice. -/
theorem steps_join_mesh_nodup (steps : List (RouterState → RouterState))
    (hsteps : ∀ f ∈ steps, RouterStep f) {s0 s : RouterState} (hm : s0.mesh = [])
    (hf : s0.fanout = []) (hk : s0.peerTopics = []) (hs : s = steps.foldl (fun r f => f r) s0)
    (p : GossipsubParameters) (sel : Select) (hsel : sel.Lawful) (standing : PeerId → Standing)
    (now : Nat) (topic t : String) :
    (peersOf (join p sel standing now topic s).1.mesh t).Nodup := by
  have hj : ∀ f ∈ steps ++ [fun r => (join p sel standing now topic r).1], RouterStep f := by
    intro f hf'
    rcases List.mem_append.1 hf' with h | h
    · exact hsteps f h
    · rw [List.mem_singleton.1 h]
      exact RouterStep.join p sel standing now topic hsel
  refine (steps_nodup_of_empty (s := (join p sel standing now topic s).1) _ hj hm hf hk ?_).1 t
  rw [List.foldl_append, ← hs]
  rfl

/-- One step keeps the explicit peers.

If no explicit peer is in a mesh before the step, none is after it. -/
private theorem step_explicit {f : RouterState → RouterState} (hf : RouterStep f)
    {r : RouterState} (h : ∀ t, ∀ q ∈ peersOf r.mesh t, q ∉ r.explicit) :
    (f r).explicit = r.explicit ∧ ∀ t, ∀ q ∈ peersOf (f r).mesh t, q ∉ (f r).explicit := by
  cases hf with
  | receive p c b pb st mi v now src rpc =>
    exact ⟨Router.receiveRpc_explicit_eq p c b pb st mi v now src rpc r,
      Router.receiveRpc_explicit p c b pb st mi v now src rpc r h⟩
  | join p sel st now topic hsel =>
    exact ⟨Membership.join_explicit_eq p sel st now topic r,
      Membership.join_explicit p sel st now topic r hsel h⟩
  | leave c now topic =>
    exact ⟨Membership.leave_explicit_eq c now topic r, Membership.leave_explicit c now topic r h⟩
  | publish p c sel st mi now m hsel =>
    dsimp only
    rw [Membership.publish_mesh, Membership.publish_explicit_eq]
    exact ⟨rfl, h⟩
  | heartbeat p c sel rank st now hsel =>
    exact ⟨Heartbeat.heartbeat_explicit_eq p c sel rank st now r,
      Heartbeat.heartbeat_explicit p c sel rank st now r hsel h⟩

/-- Along a run, the explicit peers stay those of the start, and none of them is in a mesh.

Each step of the run must be a step of the router.

The run needs a start where no explicit peer is in a mesh. -/
theorem steps_explicit (steps : List (RouterState → RouterState))
    (hsteps : ∀ f ∈ steps, RouterStep f) {s0 s : RouterState}
    (hd : ∀ t, ∀ q ∈ peersOf s0.mesh t, q ∉ s0.explicit)
    (hs : s = steps.foldl (fun r f => f r) s0) :
    s.explicit = s0.explicit ∧ ∀ t, ∀ q ∈ peersOf s.mesh t, q ∉ s.explicit := by
  rw [hs]
  refine Router.foldl_inv steps (fun r : RouterState => r.explicit = s0.explicit ∧
    ∀ t, ∀ q ∈ peersOf r.mesh t, q ∉ r.explicit) (fun r f => f r) (fun r f hf' hr => ?_)
    ⟨rfl, hd⟩
  obtain ⟨e, h⟩ := step_explicit (hsteps f hf') hr.2
  exact ⟨e.trans hr.1, h⟩

/-- An RPC after a run sends each message that it forwards at most once to each peer. -/
theorem steps_receiveRpc_forward_nodup
    -- The steps of the run.
    (steps : List (RouterState → RouterState))
    -- Each step of the run must be a step of the router.
    (hsteps : ∀ f ∈ steps, RouterStep f) {s0 s : RouterState}
    -- At the start, the router has no mesh.
    (hm : s0.mesh = [])
    -- At the start, the router has no fanout.
    (hf : s0.fanout = [])
    -- At the start, the router has no topics of peers.
    (hk : s0.peerTopics = [])
    -- At the start, the router lists each explicit peer once.
    (hx : s0.explicit.Nodup)
    -- The state `s` is the one after the run from `s0`.
    (hs : s = steps.foldl (fun r f => f r) s0)
    -- The parameters of the RPC.
    (p : GossipsubParameters)
    -- The lifetime of the seen cache is positive.
    (hp : 0 < p.seen_ttl)
    -- The choices of the router, its two backoffs in milliseconds, and the standing of each peer.
    (c : ClientChoices) (backoffMs pruneBackoffMs : Nat) (standing : PeerId → Standing)
    -- The message ID, the validation, the time, the sender and its RPC.
    (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) :
    -- The RPC forwards no message twice to the same peer.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward.Nodup
    := by
  obtain ⟨e, hd⟩ := steps_explicit steps hsteps (fun t q hq => by simp [peersOf, hm] at hq) hs
  exact Router.receiveRpc_forward_nodup p c backoffMs pruneBackoffMs standing msgId validate now
    src rpc s hp (steps_nodup_of_empty steps hsteps hm hf hk hs).1 (e ▸ hx) hd

/-- One step keeps the recorded extensions, or adds the first ones of a peer that has none. -/
private theorem step_peerExtensions_cases {f : RouterState → RouterState} (hf : RouterStep f)
    (r : RouterState) :
    (f r).peerExtensions = r.peerExtensions ∨ ∃ q e, r.peerExtensions.lookup q = none ∧
      (f r).peerExtensions = (q, e) :: r.peerExtensions := by
  cases hf with
  | receive p c b pb st mi v now src rpc =>
    dsimp only
    rw [Router.receiveRpc_peerExtensions_eq]
    split
    · exact Or.inl rfl
    · rename_i hl
      exact Or.inr ⟨src, _, Option.not_isSome_iff_eq_none.1 hl, rfl⟩
  | join p sel st now topic hsel =>
    left
    dsimp only
    unfold EthLib.Networking.Gossip.join
    split <;> rfl
  | leave c now topic =>
    left
    dsimp only
    unfold EthLib.Networking.Gossip.leave
    split <;> rfl
  | publish p c sel st mi now m hsel =>
    left
    dsimp only
    unfold publish publishPeers
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  | heartbeat p c sel rank st now hsel => exact Or.inl rfl

/-- One step keeps the extensions recorded for a peer, once the router has read its first RPC. -/
private theorem step_peerExtensions {f : RouterState → RouterState} (hf : RouterStep f)
    {r : RouterState} {q : PeerId} (h : (r.peerExtensions.lookup q).isSome) :
    (f r).peerExtensions.lookup q = r.peerExtensions.lookup q := by
  rcases step_peerExtensions_cases hf r with e | ⟨q', e', hl, e⟩ <;> rw [e]
  have hq : (q == q') = false := by
    rw [beq_eq_false_iff_ne]
    rintro rfl
    simp [hl] at h
  simp [List.lookup, hq]

/-- Along a run, the recorded extensions keep at most one entry per peer.

Each step of the run must be a step of the router, and the start must hold one entry per peer. -/
theorem steps_peerExtensions_nodup (steps : List (RouterState → RouterState))
    (hsteps : ∀ f ∈ steps, RouterStep f) {s0 s : RouterState}
    (h0 : (s0.peerExtensions.map (·.1)).Nodup) (hs : s = steps.foldl (fun r f => f r) s0) :
    (s.peerExtensions.map (·.1)).Nodup := by
  rw [hs]
  refine Router.foldl_inv steps (fun r : RouterState => (r.peerExtensions.map (·.1)).Nodup)
    (fun r f => f r) (fun r f hf hr => ?_) h0
  rcases step_peerExtensions_cases (hsteps f hf) r with e | ⟨q, e', hl, e⟩ <;> rw [e]
  · exact hr
  · exact List.nodup_map_fst_cons_of_lookup_eq_none e' hl hr

/-- Along steps without a disconnect, a peer keeps the recorded extensions of its first RPC. -/
theorem steps_peerExtensions_first
    -- The parameters and choices of the router, and its two backoffs in milliseconds.
    (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
    -- The standing of each peer, the message ID and the validation.
    (standing : PeerId → Standing) (msgId : Message → MessageId)
    (validate : Message → ValidationResult)
    -- The time, the sender, its RPC and the state before it.
    (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState)
    -- The RPC is the first of the sender, read or ignored.
    (hfirst : s.peerExtensions.lookup src = none)
    -- Each later step is a step of the router, from any peer; a disconnection is not one.
    (steps : List (RouterState → RouterState)) (hsteps : ∀ f ∈ steps, RouterStep f)
    -- The state after the RPC and the later steps.
    {s' : RouterState} (hs' : s' = steps.foldl (fun r f => f r)
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1) :
    -- The record of the sender holds the extensions of that RPC.
    s'.peerExtensions.lookup src = some rpc.control.extensions := by
  rw [hs']
  exact Router.foldl_inv steps
    (fun r : RouterState => r.peerExtensions.lookup src = some rpc.control.extensions)
    (fun r f => f r)
    (fun r f hf hr => (step_peerExtensions (hsteps f hf) (by simp [hr])).trans hr)
    (Router.receiveRpc_peerExtensions_first p c backoffMs pruneBackoffMs standing msgId validate
      now src rpc s hfirst)

/-- A step that keeps an IDONTWANT or a seen ID recorded at a time: any RPC, join, leave or publish.

Or a heartbeat, less than the lifetime of its seen cache after that time. -/
inductive StepWithin (t : Nat) : (RouterState → RouterState) → Prop where
  /-- A received RPC. -/
  | receive (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
      (standing : PeerId → Standing) (msgId : Message → MessageId)
      (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) :
      StepWithin t fun r => (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now
        src rpc r).1
  /-- A join of a topic. -/
  | join (p : GossipsubParameters) (sel : Select) (standing : PeerId → Standing) (now : Nat)
      (topic : String) :
      StepWithin t fun r => (EthLib.Networking.Gossip.join p sel standing now topic r).1
  /-- A leave of a topic. -/
  | leave (c : ClientChoices) (now : Nat) (topic : String) :
      StepWithin t fun r => (EthLib.Networking.Gossip.leave c now topic r).1
  /-- A publish of a message. -/
  | publish (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
      (standing : PeerId → Standing) (msgId : Message → MessageId) (now : Nat) (m : Message) :
      StepWithin t fun r => (EthLib.Networking.Gossip.publish p c sel standing msgId now m r).1
  /-- A heartbeat, less than its seen lifetime after the time. -/
  | heartbeat (p : GossipsubParameters) (c : ClientChoices) (sel : Select) (rank : Rank)
      (standing : PeerId → Standing) (now : Nat) (hnow : now < t + p.seen_ttl * 1000) :
      StepWithin t fun r => (EthLib.Networking.Gossip.heartbeat p c sel rank standing now r).1

/-- Publishing keeps the IDs that peers do not want. -/
private theorem publish_dontSend (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (msgId : Message → MessageId) (now : Nat) (m : Message)
    (r : RouterState) : (publish p c sel standing msgId now m r).1.dontSend = r.dontSend := by
  unfold publish publishPeers
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- A step after a time keeps every ID that a peer does not want since that time. -/
theorem StepWithin.dontSend_holds {t : Nat} {f : RouterState → RouterState} (hf : StepWithin t f)
    {r : RouterState} {q : PeerId} {id : MessageId} (h : (dontSendOf r.dontSend q).Holds id t) :
    (dontSendOf (f r).dontSend q).Holds id t := by
  cases hf with
  | receive p c b pb st mi v now src rpc =>
    exact Router.receiveRpc_dontSend p c b pb st mi v now src rpc r h
  | join p sel st now topic =>
    have e : (EthLib.Networking.Gossip.join p sel st now topic r).1.dontSend = r.dontSend := by
      unfold EthLib.Networking.Gossip.join
      split <;> rfl
    exact e ▸ h
  | leave c now topic =>
    have e : (EthLib.Networking.Gossip.leave c now topic r).1.dontSend = r.dontSend := by
      unfold EthLib.Networking.Gossip.leave
      split <;> rfl
    exact e ▸ h
  | publish p c sel st mi now m => exact (publish_dontSend p c sel st mi now m r) ▸ h
  | heartbeat p c sel rank st now hnow =>
    exact Heartbeat.heartbeat_dontSend_holds p c sel rank st now r h hnow

/-- After a peer sends an IDONTWANT for an ID, no RPC relays a message of that ID to it. -/
theorem steps_idontwant_skip
    -- The parameters and choices of the router, and its two backoffs in milliseconds.
    (p : GossipsubParameters) (c : ClientChoices)
    (backoffMs pruneBackoffMs : Nat)
    -- The standing of each peer, the message ID and the validation.
    (standing : PeerId → Standing) (msgId : Message → MessageId)
    (validate : Message → ValidationResult)
    -- The time, the sender, its RPC and the state before it.
    (now : Nat) (src : PeerId) (rpc : Rpc)
    (s : RouterState)
    -- The router reads the RPC: the sender is explicit or not graylisted.
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    {d : IDontWant}
    -- The IDONTWANT `d` is among the first ones of the RPC that the cap per heartbeat allows.
    (hd : d ∈ rpc.control.idontwant.take
      (c.maxIDontWantMessages - countOf s.counts.idontwants src))
    -- The IDONTWANT lists the bytes `b`.
    {b : ByteArray} (hb : b ∈ d.messageIds)
    {id : MessageId}
    -- The bytes `b` are the 20 bytes of the ID `id`.
    (hid : MessageId.ofBytes? b = some id)
    -- Any steps may follow, with heartbeats less than their seen lifetime after the first RPC.
    (steps : List (RouterState → RouterState)) (hsteps : ∀ f ∈ steps, StepWithin now f)
    -- The state `s'` follows the RPC and those steps.
    {s' : RouterState} (hs' : s' = steps.foldl (fun r f => f r)
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1)
    -- The last RPC may take any arguments.
    (p' : GossipsubParameters) (c' : ClientChoices) (backoffMs' pruneBackoffMs' : Nat)
    (standing' : PeerId → Standing) (msgId' : Message → MessageId)
    (validate' : Message → ValidationResult) (now' : Nat) (src' : PeerId) (rpc' : Rpc)
    -- It comes before the first plus the seen lifetime of its own parameters.
    (ht : now' < now + p'.seen_ttl * 1000)
    -- The message `m` has the ID `id` under the message ID function of the last RPC.
    {m : Message} (hm : msgId' m = id) :
    -- The last RPC does not forward `m` to the sender of the IDONTWANT.
    (src, m) ∉ (receiveRpc p' c' backoffMs' pruneBackoffMs' standing' msgId' validate' now' src'
      rpc' s').2.forward := by
  have he := Router.receiveRpc_dontSend_record p c backoffMs pruneBackoffMs standing msgId
    validate now src rpc s hn hd hb hid
  have he' : (dontSendOf s'.dontSend src).Holds id now := by
    rw [hs']
    exact Router.foldl_inv steps (fun r : RouterState => (dontSendOf r.dontSend src).Holds id now)
      (fun r f => f r) (fun r f hf hr => (hsteps f hf).dontSend_holds hr) he
  exact Router.receiveRpc_skip_dontSend p' c' backoffMs' pruneBackoffMs' standing' msgId'
    validate' now' src' rpc' s' he' ht hm

/-- Publishing keeps every ID that the seen cache holds at a time. -/
private theorem publish_seen_holds (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (msgId : Message → MessageId) (now : Nat) (m : Message)
    {r : RouterState} {id : MessageId} {t : Nat} (h : r.seen.Holds id t) :
    (publish p c sel standing msgId now m r).1.seen.Holds id t := by
  unfold publish publishPeers
  dsimp only
  split
  · exact h
  · split
    · exact Cache.holds_insert_mono _ _ _ _ h
    · split <;> exact Cache.holds_insert_mono _ _ _ _ h

/-- A step after a time keeps every ID that the seen cache holds at that time. -/
theorem StepWithin.seen_holds {t : Nat} {f : RouterState → RouterState} (hf : StepWithin t f)
    {r : RouterState} {id : MessageId} (h : r.seen.Holds id t) : (f r).seen.Holds id t := by
  cases hf with
  | receive p c b pb st mi v now src rpc =>
    exact Router.receiveRpc_seen p c b pb st mi v now src rpc r h
  | join p sel st now topic =>
    unfold EthLib.Networking.Gossip.join
    dsimp only
    split <;> exact h
  | leave c now topic =>
    unfold EthLib.Networking.Gossip.leave
    dsimp only
    split <;> exact h
  | publish p c sel st mi now m => exact publish_seen_holds p c sel st mi now m h
  | heartbeat p c sel rank st now hnow => exact Cache.holds_expire _ h hnow

/-- After an RPC forwards or delivers a message, a later RPC in the seen lifetime skips its ID.

The later message has the ID of the first, each under the ID function of its own RPC. -/
theorem steps_receiveRpc_forward_once
    -- The parameters and choices of the router, and its two backoffs in milliseconds.
    (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
    -- The standing of each peer, the message ID and the validation.
    (standing : PeerId → Standing) (msgId : Message → MessageId)
    (validate : Message → ValidationResult)
    -- The time, the sender, its RPC and the state before it.
    (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState)
    {q : PeerId} {m : Message}
    -- The first RPC forwards `m` to `q`, or delivers `m`.
    (h : (q, m) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward ∨
      m ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.delivered)
    -- Any steps may follow, with heartbeats less than their seen lifetime after the first RPC.
    (steps : List (RouterState → RouterState))
    -- Each step is an RPC, a join, a leave, a publish, such a heartbeat, or a disconnection.
    (hsteps : ∀ f ∈ steps, StepWithin now f ∨ ∃ peer, f = fun r => (disconnect peer r).1)
    -- The state `s'` follows the first RPC and those steps.
    {s' : RouterState} (hs' : s' = steps.foldl (fun r f => f r)
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1)
    -- The last RPC may take any arguments.
    (p' : GossipsubParameters) (c' : ClientChoices) (backoffMs' pruneBackoffMs' : Nat)
    (standing' : PeerId → Standing) (msgId' : Message → MessageId)
    (validate' : Message → ValidationResult) (now' : Nat) (src' : PeerId) (rpc' : Rpc)
    -- It comes before the first plus the seen lifetime of its own parameters.
    (ht : now' < now + p'.seen_ttl * 1000)
    -- The message `m'` has, under the ID function of the last RPC, the ID of `m` under the first.
    {q' : PeerId} {m' : Message} (hid : msgId' m' = msgId m) :
    -- The last RPC does not forward `m'` to `q'`.
    (q', m') ∉ (receiveRpc p' c' backoffMs' pruneBackoffMs' standing' msgId' validate' now' src'
        rpc' s').2.forward ∧
      -- The last RPC does not deliver `m'`.
      m' ∉ (receiveRpc p' c' backoffMs' pruneBackoffMs' standing' msgId' validate' now' src'
        rpc' s').2.delivered := by
  have he := Router.receiveRpc_forward_seen p c backoffMs pruneBackoffMs standing msgId validate
    now src rpc s h
  have he' : s'.seen.Holds (msgId m) now := by
    rw [hs']
    exact Router.foldl_inv steps (fun r : RouterState => r.seen.Holds (msgId m) now)
      (fun r f => f r) (fun r f hf hr => by
        rcases hsteps f hf with hw | ⟨peer, rfl⟩
        · exact hw.seen_holds hr
        · exact hr) he
  exact Router.receiveRpc_seen_skip p' c' backoffMs' pruneBackoffMs' standing' msgId' validate'
    now' src' rpc' s' he' ht hid

/-- One call that changes the state of the router, other than a heartbeat, at a time.

It is a map to the state and the output, for fixed parameters, client choices and message IDs.

The other arguments are free, and so are the choices of peers, lawful or not.

A disconnection takes no time, so any time fits it. -/
inductive IntervalStep (p : GossipsubParameters) (c : ClientChoices)
    (msgId : Message → MessageId) :
    Nat → (RouterState → RouterState × RouterOutput) → Prop where
  /-- A received RPC, from any peer. -/
  | receive (backoffMs pruneBackoffMs : Nat) (standing : PeerId → Standing)
      (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) :
      IntervalStep p c msgId now
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc)
  /-- A join of a topic. -/
  | join (sel : Select) (standing : PeerId → Standing) (now : Nat) (topic : String) :
      IntervalStep p c msgId now (EthLib.Networking.Gossip.join p sel standing now topic)
  /-- A leave of a topic. -/
  | leave (now : Nat) (topic : String) :
      IntervalStep p c msgId now (EthLib.Networking.Gossip.leave c now topic)
  /-- A publish of a message. -/
  | publish (sel : Select) (standing : PeerId → Standing) (now : Nat) (m : Message) :
      IntervalStep p c msgId now (EthLib.Networking.Gossip.publish p c sel standing msgId now m)
  /-- A publish of a partial message. -/
  | publishPartial (sel : Select) (standing : PeerId → Standing) (now : Nat) (topic : String)
      (group : ByteArray) (parts : PeerId → Option ByteArray × Option ByteArray) :
      IntervalStep p c msgId now
        (EthLib.Networking.Gossip.publishPartial p c sel standing now topic group parts)
  /-- A disconnection of a peer. -/
  | disconnect (now : Nat) (peer : PeerId) :
      IntervalStep p c msgId now (EthLib.Networking.Gossip.disconnect peer)

/-- One call that changes the state of the router, at a time: one of the above, or a heartbeat. -/
def CallStep (p : GossipsubParameters) (c : ClientChoices) (msgId : Message → MessageId)
    (now : Nat) (f : RouterState → RouterState × RouterOutput) : Prop :=
  IntervalStep p c msgId now f ∨ ∃ sel rank standing, f = heartbeat p c sel rank standing now

/-- The outputs of some calls of the router, made in order from a state. -/
def outputs : List (RouterState → RouterState × RouterOutput) → RouterState → List RouterOutput
  | [], _ => []
  | f :: fs, s => (f s).2 :: outputs fs (f s).1

/-- The IWANTs of an output that go to a peer. -/
def iwantsTo (q : PeerId) (out : RouterOutput) : List IWant :=
  (out.control.filter (·.1 = q)).flatMap (·.2.iwant)

/-- The number of messages of an ID that an output sends a peer in answer to an IWANT. -/
def answersTo (msgId : Message → MessageId) (q : PeerId) (id : MessageId) (out : RouterOutput) :
    Nat :=
  out.answers.countP fun x => x.1 = q ∧ msgId x.2 = id

/-- The cache holds each message under its own ID. -/
private def OwnIds (msgId : Message → MessageId) (cache : MessageCache) : Prop :=
  ∀ id m, cache.get id = some m → msgId m = id

/-- A put changes the message under the given ID only. -/
private theorem get_put_ne (cache : MessageCache) {id id' : MessageId} (m : Message)
    (h : id' ≠ id) : (cache.put id m).get id' = cache.get id' := by
  have hc : compare id id' ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
  simp [MessageCache.put, MessageCache.get, Std.ExtTreeMap.getElem?_insert, hc]

/-- A shift adds no message. -/
private theorem get_of_shift {cache : MessageCache} {len : Nat} {id : MessageId} {m : Message}
    (h : (cache.shift len).get id = some m) : cache.get id = some m := by
  simp only [MessageCache.shift, MessageCache.get, Std.ExtTreeMap.getElem?_filter',
    Option.map_eq_some_iff, Option.filter_eq_some_iff] at h ⊢
  obtain ⟨e, ⟨he, -⟩, hm⟩ := h
  exact ⟨e, he, hm⟩

/-- Putting messages under their own IDs keeps each message of the cache under its own ID. -/
private theorem OwnIds.puts {msgId : Message → MessageId} {cache : MessageCache}
    (h : OwnIds msgId cache) (ms : List Message) :
    OwnIds msgId (ms.foldl (fun cache m => cache.put (msgId m) m) cache) :=
  Router.foldl_inv ms (OwnIds msgId) _ (fun cache m _ hc id m' hm => by
    by_cases e : id = msgId m
    · subst e
      rw [Cache.get_put] at hm
      rw [Option.some.inj hm]
    · exact hc id m' (get_put_ne cache m e ▸ hm)) h

/-- Putting messages of other IDs keeps the message of an ID. -/
private theorem get_puts (msgId : Message → MessageId) (cache : MessageCache) {id : MessageId}
    (ms : List Message) (h : ∀ m ∈ ms, msgId m ≠ id) :
    (ms.foldl (fun cache m => cache.put (msgId m) m) cache).get id = cache.get id :=
  Router.foldl_inv ms (fun x : MessageCache => x.get id = cache.get id) _
    (fun x m hm hx => (get_put_ne x m (h m hm).symm).trans hx) rfl

variable {p : GossipsubParameters} {c : ClientChoices} {msgId : Message → MessageId}

/-- Choosing the peers of a publish keeps the counts, the message cache and the seen cache. -/
private theorem publishPeers_keep (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (now : Nat) (topic : String) (r : RouterState) :
    (publishPeers p c sel standing now topic r).1.counts = r.counts ∧
      (publishPeers p c sel standing now topic r).1.mcache = r.mcache ∧
      (publishPeers p c sel standing now topic r).1.seen = r.seen := by
  unfold publishPeers
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- A call other than an RPC and a heartbeat changes no count, and sends no IWANT and no answer. -/
private theorem IntervalStep.quiet {now : Nat} {f : RouterState → RouterState × RouterOutput}
    (hf : IntervalStep p c msgId now f) (r : RouterState) :
    -- The call is an RPC.
    (∃ b pb st v src rpc, f = receiveRpc p c b pb st msgId v now src rpc) ∨
      -- Or it keeps the counts, and sends no IWANT and no answer.
      ((f r).1.counts = r.counts ∧ (∀ x ∈ (f r).2.control, x.2.iwant = []) ∧
        (f r).2.answers = []) := by
  cases hf with
  | receive b pb st v _ src rpc => exact Or.inl ⟨b, pb, st, v, src, rpc, rfl⟩
  | join sel st _ topic =>
    right
    unfold EthLib.Networking.Gossip.join
    dsimp only
    split
    · simp
    · refine ⟨rfl, fun x hx => ?_, rfl⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      rfl
  | leave _ topic =>
    right
    unfold EthLib.Networking.Gossip.leave
    dsimp only
    split
    · simp
    · refine ⟨rfl, fun x hx => ?_, rfl⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      rfl
  | publish sel st _ m =>
    right
    unfold EthLib.Networking.Gossip.publish
    dsimp only
    split
    · simp
    · exact ⟨(publishPeers_keep p c sel st now m.topic _).1, by simp, rfl⟩
  | publishPartial sel st _ topic group parts =>
    right
    exact ⟨(publishPeers_keep p c sel st now topic r).1,
      by simp [EthLib.Networking.Gossip.publishPartial, sendPartials], rfl⟩
  | disconnect _ peer =>
    right
    exact ⟨rfl, by simp [EthLib.Networking.Gossip.disconnect], rfl⟩

/-- A call other than a heartbeat puts messages into the cache under their own IDs.

None of them has an ID that counts as seen at the time of the call. -/
private theorem IntervalStep.cache {now : Nat} {f : RouterState → RouterState × RouterOutput}
    (hf : IntervalStep p c msgId now f) (r : RouterState) :
    ∃ ms : List Message,
      -- The cache after the call has the messages `ms`, each put under its own ID.
      (f r).1.mcache = ms.foldl (fun cache m => cache.put (msgId m) m) r.mcache ∧
      -- No message of `ms` has an ID seen less than the lifetime of the seen cache ago.
      ∀ id t, r.seen.Holds id t → now < t + p.seen_ttl * 1000 → ∀ m ∈ ms, msgId m ≠ id := by
  cases hf with
  | receive b pb st v _ src rpc =>
    exact ⟨_, Router.receiveRpc_mcache_eq p c b pb st msgId v now src rpc r,
      fun id t hs ht m hm e =>
        (Router.receiveRpc_seen_skip p c b pb st msgId v now src rpc r hs ht (q := src) e).2 hm⟩
  | join sel st _ topic =>
    refine ⟨[], ?_, by simp⟩
    unfold EthLib.Networking.Gossip.join
    dsimp only
    split <;> rfl
  | leave _ topic =>
    refine ⟨[], ?_, by simp⟩
    unfold EthLib.Networking.Gossip.leave
    dsimp only
    split <;> rfl
  | publish sel st _ m =>
    unfold EthLib.Networking.Gossip.publish
    dsimp only
    split
    · exact ⟨[], rfl, by simp⟩
    · rename_i hn
      refine ⟨[m], (publishPeers_keep p c sel st now m.topic _).2.1, fun id t hs ht m' hm e => ?_⟩
      rw [List.mem_singleton.1 hm] at e
      exact hn (e ▸ Cache.contains_of_holds _ hs ht)
  | publishPartial sel st _ topic group parts =>
    exact ⟨[], (publishPeers_keep p c sel st now topic r).2.1, by simp⟩
  | disconnect _ peer => exact ⟨[], rfl, by simp⟩

/-- A call other than a heartbeat keeps every ID that the seen cache holds at a time. -/
private theorem IntervalStep.seen {now : Nat} {f : RouterState → RouterState × RouterOutput}
    (hf : IntervalStep p c msgId now f) {r : RouterState} {id : MessageId} {t : Nat}
    (h : r.seen.Holds id t) : (f r).1.seen.Holds id t := by
  cases hf with
  | receive b pb st v _ src rpc =>
    exact (StepWithin.receive p c b pb st msgId v now src rpc).seen_holds h
  | join sel st _ topic => exact (StepWithin.join p sel st now topic).seen_holds h
  | leave _ topic => exact (StepWithin.leave c now topic).seen_holds h
  | publish sel st _ m => exact (StepWithin.publish p c sel st msgId now m).seen_holds h
  | publishPartial sel st _ topic group parts =>
    have e : (EthLib.Networking.Gossip.publishPartial p c sel st now topic group parts r).1.seen =
        r.seen :=
      (publishPeers_keep p c sel st now topic r).2.2
    exact e ▸ h
  | disconnect _ peer => exact h

/-- Any call keeps each message of the cache under its own ID. -/
private theorem CallStep.ownIds {now : Nat} {f : RouterState → RouterState × RouterOutput}
    (hf : CallStep p c msgId now f) {r : RouterState} (h : OwnIds msgId r.mcache) :
    OwnIds msgId (f r).1.mcache := by
  rcases hf with hf | ⟨sel, rank, st, rfl⟩
  · obtain ⟨ms, e, -⟩ := hf.cache r
    rw [e]
    exact h.puts ms
  · exact fun id m hm => h id m (get_of_shift (len := p.mcache_len) hm)

/-- A call other than a heartbeat counts the IWANTs and the IDs that it asks a peer for. -/
private theorem IntervalStep.iwants {now : Nat} {f : RouterState → RouterState × RouterOutput}
    (hf : IntervalStep p c msgId now f) (r : RouterState) (q : PeerId) :
    -- The count of IHAVEs grows by at least the IWANTs.
    --
    -- Within the cap it stays within the cap, and past the cap it does not grow.
    (iwantsTo q (f r).2).length + countOf r.counts.ihaves q ≤ countOf (f r).1.counts.ihaves q ∧
      countOf (f r).1.counts.ihaves q ≤ max (countOf r.counts.ihaves q) c.maxIHaveMessages ∧
      -- The count of asked IDs grows by the IDs of the IWANTs.
      --
      -- Within the cap it stays within the cap, and past the cap it does not grow.
      ((iwantsTo q (f r).2).flatMap (·.messageIds)).length + countOf r.counts.requested q ≤
        countOf (f r).1.counts.requested q ∧
      countOf (f r).1.counts.requested q ≤
        max (countOf r.counts.requested q) c.maxIHaveLength := by
  rcases hf.quiet r with ⟨b, pb, st, v, src, rpc, rfl⟩ | ⟨hk, hw, -⟩
  · -- Every control message with an IWANT goes to the sender.
    have hsrc : ∀ x ∈ (receiveRpc p c b pb st msgId v now src rpc r).2.control, x.1 ≠ src →
        x.2.iwant = [] := fun x hx hne => List.eq_nil_iff_forall_not_mem.2 fun w hw =>
      hne (Router.receiveRpc_ihave p c b pb st msgId v now src rpc r hx hw).1
    by_cases hq : q = src
    · subst hq
      have e : iwantsTo q (receiveRpc p c b pb st msgId v now q rpc r).2 =
          (receiveRpc p c b pb st msgId v now q rpc r).2.control.flatMap (·.2.iwant) := by
        unfold iwantsTo
        generalize (receiveRpc p c b pb st msgId v now q rpc r).2.control = l at hsrc
        induction l with
        | nil => rfl
        | cons x l ih =>
          have ih := ih fun y hy => hsrc y (List.mem_cons_of_mem _ hy)
          by_cases hx : x.1 = q
          · simp [hx, ih]
          · simp [hx, ih, hsrc x List.mem_cons_self hx]
      obtain ⟨i1, i2⟩ := Router.receiveRpc_ihave_count p c b pb st msgId v now q rpc r
      obtain ⟨r1, r2⟩ := Router.receiveRpc_requested p c b pb st msgId v now q rpc r
      rw [e]
      exact ⟨i2, i1, by omega, r2⟩
    · have e : iwantsTo q (receiveRpc p c b pb st msgId v now src rpc r).2 = [] := by
        refine List.flatMap_eq_nil_iff.2 fun x hx => ?_
        obtain ⟨hx, hxq⟩ := List.mem_filter.1 hx
        exact hsrc x hx fun h => hq ((of_decide_eq_true hxq).symm.trans h)
      obtain ⟨k1, k2, -⟩ := Router.receiveRpc_counts_other p c b pb st msgId v now src rpc r hq
      rw [e, k1, k2]
      simp [Nat.le_max_left]
  · have e : iwantsTo q (f r).2 = [] :=
      List.flatMap_eq_nil_iff.2 fun x hx => hw x (List.mem_filter.1 hx).1
    rw [e, hk]
    simp [Nat.le_max_left]

/-- A call other than a heartbeat counts the messages of an ID that it sends a peer as answers.

It needs a cache that holds each message under its own ID. -/
private theorem IntervalStep.answers {now : Nat} {f : RouterState → RouterState × RouterOutput}
    (hf : IntervalStep p c msgId now f) {r : RouterState} (h : OwnIds msgId r.mcache)
    (q : PeerId) (id : MessageId) :
    -- The count of answers of the ID grows by the answers.
    --
    -- Within the limit it stays within the limit, and past the limit it does not grow.
    answersTo msgId q id (f r).2 + countOf r.counts.answered (q, id) =
        countOf (f r).1.counts.answered (q, id) ∧
      countOf (f r).1.counts.answered (q, id) ≤
        max (countOf r.counts.answered (q, id)) c.gossipRetransmission ∧
      -- An answer needs the message in the cache.
      ((f r).1.mcache.get id = none → answersTo msgId q id (f r).2 = 0) := by
  have h' : OwnIds msgId (f r).1.mcache := CallStep.ownIds (Or.inl hf) h
  rcases hf.quiet r with ⟨b, pb, st, v, src, rpc, rfl⟩ | ⟨hk, -, ha⟩
  · by_cases hq : q = src
    · subst hq
      obtain ⟨hle, a, ha, hget, hcount⟩ :=
        Router.receiveRpc_answered p c b pb st msgId v now q rpc r
      -- Each answer sends the message of its ID, and the message has that ID.
      have e : answersTo msgId q id (receiveRpc p c b pb st msgId v now q rpc r).2 =
          (a.filter (·.1 = id)).length := by
        unfold answersTo
        rw [ha, List.countP_map, ← List.countP_eq_length_filter]
        refine List.countP_congr fun x hx => ?_
        simp [h' x.1 x.2 (hget x hx)]
      refine ⟨by rw [e, hcount id]; omega, hle id, fun hn => ?_⟩
      rw [e, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx hxi
      have := hget x hx
      rw [of_decide_eq_true hxi, hn] at this
      cases this
    · have e : answersTo msgId q id (receiveRpc p c b pb st msgId v now src rpc r).2 = 0 := by
        refine List.countP_eq_zero.2 fun x hx hxq => ?_
        exact hq ((of_decide_eq_true hxq).1.symm.trans
          (Router.receiveRpc_iwant p c b pb st msgId v now src rpc r hx).1)
      rw [e, (Router.receiveRpc_counts_other p c b pb st msgId v now src rpc r hq).2.2 id]
      simp [Nat.le_max_left]
  · have e : answersTo msgId q id (f r).2 = 0 := by simp [answersTo, ha]
    rw [e, hk]
    simp [Nat.le_max_left]

/-- Along any calls, the message cache keeps each message under its own ID.

An empty cache does so, and so does the cache after any calls from an empty one. -/
theorem steps_mcache_id
    -- The message ID function, the same for all calls.
    {msgId : Message → MessageId}
    -- The first cache holds each message under its own ID.
    {s : RouterState} (h : ∀ id m, s.mcache.get id = some m → msgId m = id)
    -- The calls, heartbeats included.
    (steps : List (RouterState → RouterState × RouterOutput))
    -- Each has its own parameters, choices and time.
    (hsteps : ∀ f ∈ steps, ∃ p c now, CallStep p c msgId now f) :
    -- The last cache does so too.
    ∀ id m, (steps.foldl (fun r f => (f r).1) s).mcache.get id = some m → msgId m = id :=
  Router.foldl_inv steps (fun r : RouterState => OwnIds msgId r.mcache) _
    (fun _ f hf hr => by
      obtain ⟨p, c, now, hf⟩ := hsteps f hf
      exact hf.ownIds hr) h

/-- Between two heartbeats, a peer gets IWANTs, asked IDs and answers only within the limits. -/
theorem steps_gossip_budget
    -- The parameters and choices of the router, and the message ID.
    (p : GossipsubParameters) (c : ClientChoices) (msgId : Message → MessageId)
    -- Any state of the router, such as the one after a heartbeat.
    (s : RouterState)
    -- The calls that follow, from any peers.
    (steps : List (RouterState → RouterState × RouterOutput))
    -- None is a heartbeat, and all use the parameters, the choices and the message ID.
    (hsteps : ∀ f ∈ steps, ∃ now, IntervalStep p c msgId now f)
    -- The peer, connected or not.
    (q : PeerId) :
    -- The IWANTs that these calls send the peer.
    let wants := (outputs steps s).flatMap (iwantsTo q)
    -- They are at most what the peer has left of the cap of IHAVEs; a heartbeat leaves all of it.
    wants.length ≤ c.maxIHaveMessages - countOf s.counts.ihaves q ∧
      -- The IDs that they ask for are at most what it has left of the cap of asked IDs.
      (wants.flatMap (·.messageIds)).length ≤
        c.maxIHaveLength - countOf s.counts.requested q ∧
      -- Take a cache that holds each message under its own ID, as `steps_mcache_id` gives.
      ((∀ id m, s.mcache.get id = some m → msgId m = id) →
        -- Then the answers with a message of each ID are at most what it has left of the limit.
        ∀ id, ((outputs steps s).map (answersTo msgId q id)).sum ≤
          c.gossipRetransmission - countOf s.counts.answered (q, id)) := by
  dsimp only
  induction steps generalizing s with
  | nil => simp [outputs]
  | cons f fs ih =>
    obtain ⟨now, hf⟩ := hsteps f List.mem_cons_self
    obtain ⟨w, i, a⟩ := ih (s := (f s).1) (fun g hg => hsteps g (List.mem_cons_of_mem _ hg))
    obtain ⟨f1, f2, f3, f4⟩ := hf.iwants s q
    simp only [outputs, List.flatMap_cons, List.flatMap_append, List.length_append, List.map_cons,
      List.sum_cons]
    refine ⟨by omega, by omega, fun hown id => ?_⟩
    have a := a (CallStep.ownIds (r := s) (Or.inl hf) hown) id
    obtain ⟨g1, g2, -⟩ := hf.answers (r := s) hown q id
    omega

/-- While an ID counts as seen, a peer gets its message in answer to IWANTs only within the limit.

This holds whatever heartbeats and reconnections come between. -/
theorem steps_answers_budget
    -- The parameters and choices of the router, and the message ID.
    (p : GossipsubParameters) (c : ClientChoices) (msgId : Message → MessageId)
    -- The cache holds each message under its own ID, as `steps_mcache_id` gives.
    {s : RouterState} (hown : ∀ id m, s.mcache.get id = some m → msgId m = id)
    -- The seen cache holds the ID with the time `t` or later, as after a delivery or a publish.
    {id : MessageId} {t : Nat} (hseen : s.seen.Holds id t)
    -- The calls that follow, heartbeats included, from any peers.
    (steps : List (RouterState → RouterState × RouterOutput))
    -- Each comes less than the lifetime of the seen cache after `t`.
    (hsteps : ∀ f ∈ steps, ∃ now < t + p.seen_ttl * 1000, CallStep p c msgId now f)
    -- The peer, connected or not.
    (q : PeerId) :
    -- The answers with a message of the ID are at most what the ID has left of the limit.
    ((outputs steps s).map (answersTo msgId q id)).sum ≤
        c.gossipRetransmission - countOf s.counts.answered (q, id) ∧
      -- Once the message has left the cache, there are none.
      (s.mcache.get id = none → ((outputs steps s).map (answersTo msgId q id)).sum = 0) := by
  -- Without the message in the cache, no answer comes, since no call puts a seen ID back.
  suffices H : ((outputs steps s).map (answersTo msgId q id)).sum ≤
      if (s.mcache.get id).isSome then
        c.gossipRetransmission - countOf s.counts.answered (q, id) else 0 by
    refine ⟨?_, fun hn => by simpa [hn] using H⟩
    split at H <;> omega
  induction steps generalizing s with
  | nil => simp [outputs]
  | cons f fs ih =>
    obtain ⟨now, hnow, hf⟩ := hsteps f List.mem_cons_self
    simp only [outputs, List.map_cons, List.sum_cons]
    rcases hf with hf | ⟨sel, rank, st, rfl⟩
    · have h := ih (s := (f s).1) (CallStep.ownIds (r := s) (Or.inl hf) hown) (hf.seen hseen)
        (fun g hg => hsteps g (List.mem_cons_of_mem _ hg))
      obtain ⟨g1, g2, g3⟩ := hf.answers (r := s) hown q id
      obtain ⟨ms, e, hms⟩ := hf.cache s
      have hget : (f s).1.mcache.get id = s.mcache.get id := by
        rw [e]
        exact get_puts msgId s.mcache ms (hms id t hseen hnow)
      rw [hget] at h g3
      cases hc : s.mcache.get id with
      | none =>
        have := g3 hc
        simp only [hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h ⊢
        omega
      | some m =>
        simp only [hc, Option.isSome_some, ↓reduceIte] at h ⊢
        omega
    · -- A heartbeat sends no answer, and drops the count only with the message.
      have h := ih (s := (heartbeat p c sel rank st now s).1)
        (CallStep.ownIds (p := p) (c := c) (now := now) (r := s) (Or.inr ⟨sel, rank, st, rfl⟩) hown)
        (Cache.holds_expire _ hseen hnow) (fun g hg => hsteps g (List.mem_cons_of_mem _ hg))
      have h1 : answersTo msgId q id (heartbeat p c sel rank st now s).2 = 0 := rfl
      have h2 := (Heartbeat.heartbeat_counts p c sel rank st now s).2.2 (q, id)
      dsimp only at h2
      rw [h1, Nat.zero_add]
      cases hc : (heartbeat p c sel rank st now s).1.mcache.get id with
      | none => exact Nat.le_trans (by simpa [hc] using h) (Nat.zero_le _)
      | some m =>
        have hc' : s.mcache.get id = some m := get_of_shift (len := p.mcache_len) hc
        simp only [hc, hc', Option.isSome_some, ↓reduceIte] at h h2 ⊢
        rwa [h2] at h

end EthLib.Networking.Proofs.Gossip.Steps
