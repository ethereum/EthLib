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

A peer gets gossip within the limits between heartbeats, and answers within theirs while seen.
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

/-- One call other than a heartbeat that changes the state of the router at a given time.

It maps a state to a state and an output, for fixed parameters, choices and message ID function.

Unlike the steps above, it keeps what the call sends, and its time is the time of the call.

The other arguments are free, and so is the selection of peers, lawful or not. -/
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
  /-- A disconnection of a peer; it takes no time, so any time fits it. -/
  | disconnect (now : Nat) (peer : PeerId) :
      IntervalStep p c msgId now (EthLib.Networking.Gossip.disconnect peer)

/-- One call that changes the state of the router at a given time: one above, or a heartbeat. -/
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

/-- Putting messages of other IDs keeps the message of an ID. -/
private theorem get_puts (msgId : Message → MessageId) (cache : MessageCache) {id : MessageId}
    (ms : List Message) (h : ∀ m ∈ ms, msgId m ≠ id) :
    (ms.foldl (fun cache m => cache.put (msgId m) m) cache).get id = cache.get id :=
  Router.foldl_inv ms (fun x : MessageCache => x.get id = cache.get id) _
    (fun x m hm hx => (Cache.get_put_of_ne x m (h m hm).symm).trans hx) rfl

variable {p : GossipsubParameters} {c : ClientChoices} {msgId : Message → MessageId}

/-- A call other than a heartbeat and an RPC of a peer keeps its counts, and sends it nothing. -/
private theorem IntervalStep.quiet {now : Nat} {f : RouterState → RouterState × RouterOutput}
    (hf : IntervalStep p c msgId now f) (r : RouterState) (q : PeerId) :
    -- The call is an RPC of the peer.
    (∃ b pb st v rpc, f = receiveRpc p c b pb st msgId v now q rpc) ∨
      -- Or it keeps the counts of the peer, and sends it no IWANT and no answer.
      (countOf (f r).1.counts.ihaves q = countOf r.counts.ihaves q ∧
        countOf (f r).1.counts.requested q = countOf r.counts.requested q ∧
        (∀ id, countOf (f r).1.counts.answered (q, id) = countOf r.counts.answered (q, id)) ∧
        iwantsTo q (f r).2 = [] ∧ ∀ id, answersTo msgId q id (f r).2 = 0) := by
  -- A call that keeps every count, and sends no IWANT and no answer.
  have keep (hk : (f r).1.counts = r.counts) (hw : ∀ x ∈ (f r).2.control, x.2.iwant = [])
      (ha : (f r).2.answers = []) :
      (∃ b pb st v rpc, f = receiveRpc p c b pb st msgId v now q rpc) ∨
        (countOf (f r).1.counts.ihaves q = countOf r.counts.ihaves q ∧
          countOf (f r).1.counts.requested q = countOf r.counts.requested q ∧
          (∀ id, countOf (f r).1.counts.answered (q, id) = countOf r.counts.answered (q, id)) ∧
          iwantsTo q (f r).2 = [] ∧ ∀ id, answersTo msgId q id (f r).2 = 0) :=
    Or.inr ⟨by rw [hk], by rw [hk], fun _ => by rw [hk],
      List.flatMap_eq_nil_iff.2 fun x hx => hw x (List.mem_filter.1 hx).1,
      fun _ => by simp [answersTo, ha]⟩
  cases hf with
  | receive b pb st v _ src rpc =>
    by_cases hq : q = src
    · exact Or.inl ⟨b, pb, st, v, rpc, hq ▸ rfl⟩
    · obtain ⟨k1, k2, k3⟩ := Router.receiveRpc_counts_other p c b pb st msgId v now src rpc r hq
      refine Or.inr ⟨k1, k2, k3, List.flatMap_eq_nil_iff.2 fun x hx => ?_,
        fun _ => List.countP_eq_zero.2 fun x hx hxq => ?_⟩
      · obtain ⟨hx, hxq⟩ := List.mem_filter.1 hx
        exact List.eq_nil_iff_forall_not_mem.2 fun w hw => hq
          ((of_decide_eq_true hxq).symm.trans (Router.receiveRpc_ihave p c b pb st msgId v now
            src rpc r hx hw).1)
      · exact hq ((of_decide_eq_true hxq).1.symm.trans
          (Router.receiveRpc_iwant p c b pb st msgId v now src rpc r hx).1)
  | join _ _ _ _ | leave _ _ =>
    simp only [EthLib.Networking.Gossip.join, EthLib.Networking.Gossip.leave] at keep ⊢
    refine keep (by split <;> rfl) (fun x hx => ?_) (by split <;> rfl)
    split at hx
    · simp at hx
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      rfl
  | publish sel st _ m =>
    unfold EthLib.Networking.Gossip.publish at keep ⊢
    dsimp only at keep ⊢
    refine keep ?_ (by split <;> simp) (by split <;> rfl)
    split
    · rfl
    · exact (Membership.publishPeers_keep p c sel st now m.topic _).2.2.1
  | publishPartial sel st _ topic group parts =>
    exact keep (Membership.publishPeers_keep p c sel st now topic r).2.2.1
      (by simp [EthLib.Networking.Gossip.publishPartial, sendPartials]) rfl
  | disconnect _ peer => exact keep rfl (by simp [EthLib.Networking.Gossip.disconnect]) rfl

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
  | join _ _ _ _ | leave _ _ =>
    refine ⟨[], ?_, by simp⟩
    simp only [EthLib.Networking.Gossip.join, EthLib.Networking.Gossip.leave]
    split <;> rfl
  | publish sel st _ m =>
    unfold EthLib.Networking.Gossip.publish
    dsimp only
    split
    · exact ⟨[], rfl, by simp⟩
    · rename_i hn
      refine ⟨[m], (Membership.publishPeers_keep p c sel st now m.topic _).2.2.2,
        fun id t hs ht m' hm e => ?_⟩
      rw [List.mem_singleton.1 hm] at e
      exact hn (e ▸ Cache.contains_of_holds _ hs ht)
  | publishPartial sel st _ topic group parts =>
    exact ⟨[], (Membership.publishPeers_keep p c sel st now topic r).2.2.2, by simp⟩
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
      (Membership.publishPeers_keep p c sel st now topic r).1
    exact e ▸ h
  | disconnect _ peer => exact h

/-- Any call keeps each message of the cache under its own ID. -/
private theorem CallStep.ownIds {now : Nat} {f : RouterState → RouterState × RouterOutput}
    (hf : CallStep p c msgId now f) {r : RouterState} (h : OwnIds msgId r.mcache) :
    OwnIds msgId (f r).1.mcache := by
  rcases hf with hf | ⟨sel, rank, st, rfl⟩
  · obtain ⟨ms, e, -⟩ := hf.cache r
    rw [e]
    -- Each put keeps the property, since it puts a message under its own ID.
    refine Router.foldl_inv ms (OwnIds msgId) _ (fun cache m _ hc id m' hm => ?_) h
    by_cases e : id = msgId m
    · subst e
      rw [Cache.get_put] at hm
      rw [Option.some.inj hm]
    · exact hc id m' (Cache.get_put_of_ne cache m e ▸ hm)
  · exact fun id m hm => h id m (Cache.get_of_get_shift (len := p.mcache_len) hm)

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
  rcases hf.quiet r q with ⟨b, pb, st, v, rpc, rfl⟩ | ⟨k1, k2, -, hw, -⟩
  · -- Every control message with an IWANT goes to the sender.
    have e : iwantsTo q (receiveRpc p c b pb st msgId v now q rpc r).2 =
        (receiveRpc p c b pb st msgId v now q rpc r).2.control.flatMap (·.2.iwant) := by
      have hsrc : ∀ x ∈ (receiveRpc p c b pb st msgId v now q rpc r).2.control, x.1 ≠ q →
          x.2.iwant = [] := fun x hx hne => List.eq_nil_iff_forall_not_mem.2 fun w hw =>
        hne (Router.receiveRpc_ihave p c b pb st msgId v now q rpc r hx hw).1
      unfold iwantsTo
      generalize (receiveRpc p c b pb st msgId v now q rpc r).2.control = l at hsrc
      induction l with
      | nil => rfl
      | cons x l ih => by_cases hx : x.1 = q <;> simp_all
    obtain ⟨i1, i2⟩ := Router.receiveRpc_ihave_count p c b pb st msgId v now q rpc r
    obtain ⟨r1, r2⟩ := Router.receiveRpc_requested p c b pb st msgId v now q rpc r
    rw [e]
    exact ⟨i2, i1, by omega, r2⟩
  · rw [hw, k1, k2]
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
  rcases hf.quiet r q with ⟨b, pb, st, v, rpc, rfl⟩ | ⟨-, -, k3, -, ha⟩
  · obtain ⟨hle, a, ha, hget, hcount⟩ :=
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
  · rw [ha, k3]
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
      -- Take a cache that holds each message under its own ID, as any calls from an empty one keep.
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
    -- The cache holds each message under its own ID, as any calls from an empty one keep.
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
    have hown' := hf.ownIds hown
    have ih := fun s hown hseen => ih (s := s) hown hseen fun g hg =>
      hsteps g (List.mem_cons_of_mem _ hg)
    simp only [outputs, List.map_cons, List.sum_cons]
    rcases hf with hf | ⟨sel, rank, st, rfl⟩
    · have h := ih _ hown' (hf.seen hseen)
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
      have h := ih _ hown' (Cache.holds_expire _ hseen hnow)
      have h1 : answersTo msgId q id (heartbeat p c sel rank st now s).2 = 0 := rfl
      have h2 := (Heartbeat.heartbeat_counts p c sel rank st now s).2.2 (q, id)
      dsimp only at h2
      rw [h1, Nat.zero_add]
      cases hc : (heartbeat p c sel rank st now s).1.mcache.get id with
      | none => exact Nat.le_trans (by simpa [hc] using h) (Nat.zero_le _)
      | some m =>
        have hc' : s.mcache.get id = some m := Cache.get_of_get_shift (len := p.mcache_len) hc
        simp only [hc, hc', Option.isSome_some, ↓reduceIte] at h h2 ⊢
        rwa [h2] at h

/-! ## Pull delivery of a fresh publication -/

/-- Publishing a new message puts it in the message cache and keeps the counts and joined topics. -/
private theorem publish_new_fields (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (msgId : Message → MessageId) (now : Nat) (m : Message)
    (s : RouterState)
    -- The seen cache does not hold the ID of the message.
    (new : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false) :
    -- The message cache gains the message under its ID.
    (publish p c sel standing msgId now m s).1.mcache = s.mcache.put (msgId m) m ∧
    -- The counts of gossip are unchanged.
    (publish p c sel standing msgId now m s).1.counts = s.counts ∧
    -- The joined topics are unchanged.
    (publish p c sel standing msgId now m s).1.topics = s.topics := by
  simp only [publish, new, Bool.false_eq_true, ↓reduceIte]
  have keep := Membership.publishPeers_keep p c sel standing now m.topic
    { s with seen := s.seen.insert now (msgId m), mcache := s.mcache.put (msgId m) m }
  refine ⟨keep.2.2.2, keep.2.2.1, ?_⟩
  unfold publishPeers
  split <;> (try split) <;> rfl

/-- After a put, the gossip IDs of the message topic start with the new ID. -/
private theorem gossipIds_put_head (cache : MessageCache) (id : MessageId) (m : Message)
    {gossip : Nat} (pos : 0 < gossip) :
    ∃ tail, (cache.put id m).gossipIds gossip m.topic = id :: tail := by
  cases gossip with
  | zero => omega
  | succ n =>
    cases h : cache.windows <;>
      simp [MessageCache.gossipIds, MessageCache.put, h]

/-- A control message of the output is sent as one RPC. -/
private theorem mem_rpcs_of_control {o : RouterOutput} {q : PeerId} {ctl : Control}
    (h : (q, ctl) ∈ o.control) : (q, ({ control := ctl } : Rpc)) ∈ o.rpcs :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(q, ctl), h, rfl⟩))

/-- An IHAVE that leads with an unseen ID, in a joined topic and within the caps, gets an IWANT. -/
private theorem receiveRpc_ihave_iwant (p : GossipsubParameters) (c : ClientChoices)
    (backoffMs pruneBackoffMs : Nat) (standing : PeerId → Standing)
    (msgId : Message → MessageId) (validate : Message → ValidationResult) (now : Nat)
    (s : RouterState) (src : PeerId) (topic : String) (id : MessageId) (tail : List MessageId)
    -- The router has not seen the advertised ID.
    (fresh : s.seen.contains now (p.seen_ttl * 1000) id = false)
    -- The router joined the topic.
    (joined : topic ∈ s.topics)
    -- The sender is not graylisted.
    (notGraylisted : (standing src).belowGraylist = false)
    -- The sender is not below the gossip threshold.
    (aboveGossip : (standing src).belowGossip = false)
    -- The router has room for one more IHAVE from the sender.
    (ihaveRoom : countOf s.counts.ihaves src < c.maxIHaveMessages)
    -- The router may request one more message ID from the sender.
    (room : countOf s.counts.requested src < c.maxIHaveLength) :
    -- The seen cache is unchanged.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
      { control := { ihave := [
        { topicId := topic
          messageIds := (id :: tail).map MessageId.toBytes }] } } s).1.seen = s.seen ∧
    -- The joined topics are unchanged.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
      { control := { ihave := [
        { topicId := topic
          messageIds := (id :: tail).map MessageId.toBytes }] } } s).1.topics = s.topics ∧
    -- The router answers with an IWANT that names the advertised ID first.
    ∃ more, (src, ({ control := { iwant := [{ messageIds := id.toBytes :: more }] } } : Rpc)) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
        { control := { ihave := [
          { topicId := topic
            messageIds := (id :: tail).map MessageId.toBytes }] } } s).2.rpcs := by
  have front : ∃ xs,
      (wantedIds s.seen now (p.seen_ttl * 1000) ((id :: tail).map MessageId.toBytes)).take
        (c.maxIHaveLength - countOf s.counts.requested src) = id.toBytes :: xs := by
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero
      (show c.maxIHaveLength - countOf s.counts.requested src ≠ 0 by omega)
    rw [e]
    simp [wantedIds, Cache.ofBytes?_toBytes, fresh, List.eraseDups_cons]
  obtain ⟨xs, e⟩ := front
  simp only [receiveRpc, notGraylisted, aboveGossip, Bool.false_eq_true, false_and, ↓reduceIte,
    List.foldl_nil, List.foldl_cons, receiveIHave, Nat.not_le.mpr ihaveRoom, joined,
    not_true_eq_false, e, receiveIDontWants, List.take_nil]
  exact ⟨trivial, trivial, xs, mem_rpcs_of_control (by simp)⟩

/-- An IWANT that names a cached message first gets it back, within the retransmission limit. -/
private theorem receiveRpc_iwant_publish (p : GossipsubParameters) (c : ClientChoices)
    (backoffMs pruneBackoffMs : Nat) (standing : PeerId → Standing)
    (msgId : Message → MessageId) (validate : Message → ValidationResult) (now : Nat)
    (s : RouterState) (src : PeerId) (m : Message) (more : List ByteArray)
    -- The requesting peer is not graylisted.
    (notGraylisted : (standing src).belowGraylist = false)
    -- The requesting peer is not below the gossip threshold.
    (aboveGossip : (standing src).belowGossip = false)
    -- The message cache holds the message.
    (cached : s.mcache.get (msgId m) = some m)
    -- The answers of this message to the peer are below the retransmission limit.
    (retry : countOf s.counts.answered (src, msgId m) < c.gossipRetransmission) :
    -- The router answers with a publish RPC that carries the message.
    (src, ({ publish := [m] } : Rpc)) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
        { control := { iwant := [{ messageIds := (msgId m).toBytes :: more }] } } s).2.rpcs := by
  have cache : (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
      { control := { iwant := [{ messageIds := (msgId m).toBytes :: more }] } }
      s).1.mcache.get (msgId m) = some m := by
    simp only [receiveRpc, notGraylisted, aboveGossip, Bool.false_eq_true, false_and, ↓reduceIte,
      List.foldl_nil, receiveIDontWants, List.take_nil]
    exact cached
  have answer := Router.receiveRpc_answer_mem p c backoffMs pruneBackoffMs standing msgId validate
    now src _ s (by simp [notGraylisted]) (by simp [aboveGossip]) rfl (List.mem_cons_self ..)
    (Cache.ofBytes?_toBytes _) cache retry
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨(src, m), List.mem_append_right _ answer, rfl⟩))

/-- Gossip Emission and Message Processing: a fresh publication reaches a chosen gossip peer. -/
theorem publish_heartbeat_pull_delivery (p : GossipsubParameters) (c : ClientChoices)
    (sel : Select) (rank : Rank) (backoffMs pruneBackoffMs : Nat)
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    (publishedAt now : Nat) (m : Message)
    -- The publisher's standing of its peers, and the gossip peer's standing of its own peers.
    (standing peerStanding : PeerId → Standing)
    -- The publisher's router and the gossip peer's router.
    (s peerState : RouterState)
    -- The publisher's name for the gossip peer, and the gossip peer's name for the publisher.
    (peer publisher : PeerId)
    -- The message cache keeps at least two windows.
    (history : 1 < p.mcache_len)
    -- Gossip names the IDs of at least one window.
    (gossip : 0 < p.mcache_gossip)
    -- The publisher has not seen the message.
    (new : s.seen.contains publishedAt (p.seen_ttl * 1000) (msgId m) = false)
    -- The publisher joined the topic of the message.
    (topic : m.topic ∈ s.topics)
    -- The gossip peer has not seen the message.
    (fresh : peerState.seen.contains now (p.seen_ttl * 1000) (msgId m) = false)
    -- The gossip peer joined the topic of the message.
    (joined : m.topic ∈ peerState.topics)
    -- The gossip peer accepts the message.
    (valid : validate m = .accept)
    -- The gossip peer does not graylist the publisher.
    (publisherGray : (peerStanding publisher).belowGraylist = false)
    -- The gossip peer does not score the publisher below the gossip threshold.
    (publisherGossip : (peerStanding publisher).belowGossip = false)
    -- The publisher does not graylist the gossip peer.
    (peerGray : (standing peer).belowGraylist = false)
    -- The publisher does not score the gossip peer below the gossip threshold.
    (peerGossip : (standing peer).belowGossip = false)
    -- The gossip peer has room for one more IHAVE from the publisher.
    (ihaveRoom : countOf peerState.counts.ihaves publisher < c.maxIHaveMessages)
    -- The gossip peer may request one more message ID, the first of the IHAVE, from the publisher.
    (room : countOf peerState.counts.requested publisher < c.maxIHaveLength)
    -- The answers of this message to the gossip peer are below the retransmission limit.
    (retry : countOf s.counts.answered (peer, msgId m) < c.gossipRetransmission)
    -- The heartbeat after the publish chooses the gossip peer for the topic of the message.
    (chosen : peer ∈ gossipPeers p c sel standing
      (heartbeat p c sel rank standing now (publish p c sel standing msgId publishedAt m s).1).1
      m.topic)
    -- The gossip peer gets full messages on that topic, not partial ones.
    (full : getsPartial c
      (heartbeat p c sel rank standing now (publish p c sel standing msgId publishedAt m s).1).1
      peer m.topic = false) :
    -- Some further IDs of the IWANT and of the IHAVE, after the ID of the message.
    ∃ (more : List ByteArray) (tail : List MessageId),
      -- The heartbeat sends the gossip peer an IHAVE that names the message first.
      (peer, ({ control := { ihave := [
          { topicId := m.topic
            messageIds := (msgId m :: tail).map MessageId.toBytes }] } } : Rpc)) ∈
        (heartbeat p c sel rank standing now
          (publish p c sel standing msgId publishedAt m s).1).2.rpcs ∧
      -- The gossip peer answers that IHAVE with an IWANT that names the message first.
      (publisher,
          ({ control := { iwant := [{ messageIds := (msgId m).toBytes :: more }] } } : Rpc)) ∈
        (receiveRpc p c backoffMs pruneBackoffMs peerStanding msgId validate now publisher
          { control := { ihave := [
            { topicId := m.topic
              messageIds := (msgId m :: tail).map MessageId.toBytes }] } } peerState).2.rpcs ∧
      -- The publisher answers that IWANT with a publish RPC that carries the message.
      (peer, ({ publish := [m] } : Rpc)) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now peer
          { control := { iwant := [{ messageIds := (msgId m).toBytes :: more }] } }
          (heartbeat p c sel rank standing now
            (publish p c sel standing msgId publishedAt m s).1).1).2.rpcs ∧
      -- The gossip peer delivers the message from that publish RPC.
      (receiveRpc p c backoffMs pruneBackoffMs peerStanding msgId validate now publisher
        { publish := [m] }
        (receiveRpc p c backoffMs pruneBackoffMs peerStanding msgId validate now publisher
          { control := { ihave := [
            { topicId := m.topic
              messageIds := (msgId m :: tail).map MessageId.toBytes }] } }
          peerState).1).2.delivered = [m] := by
  obtain ⟨cache, counts, topics⟩ := publish_new_fields p c sel standing msgId publishedAt m s new
  obtain ⟨tail, first⟩ := gossipIds_put_head s.mcache (msgId m) m gossip
  obtain ⟨seen, joined', more, request⟩ := receiveRpc_ihave_iwant p c backoffMs pruneBackoffMs
    peerStanding msgId validate now peerState publisher m.topic (msgId m) tail fresh joined
    publisherGray publisherGossip ihaveRoom room
  refine ⟨more, tail, ?_, request, ?_, ?_⟩
  · -- The heartbeat reads the cache of the publish, whose gossip IDs lead with the message.
    apply mem_rpcs_of_control
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨_, List.mem_map.mpr ⟨m.topic, List.mem_append_left _ (topics ▸ topic), rfl⟩, ?_⟩
    dsimp only [gossipOf]
    rw [cache, first]
    refine List.mem_map.mpr ⟨peer, List.mem_filter.mpr ⟨chosen, ?_⟩, rfl⟩
    change (!getsPartial c (heartbeat p c sel rank standing now
      (publish p c sel standing msgId publishedAt m s).1).1 peer m.topic) = true
    rw [full]
    rfl
  · -- One shift keeps the message in the cache, and with it the count of its answers.
    have kept : (heartbeat p c sel rank standing now
        (publish p c sel standing msgId publishedAt m s).1).1.mcache.get (msgId m) = some m := by
      simp only [heartbeat, cache]
      exact (Cache.get_shift_iterate s.mcache (msgId m) m (by omega : 0 < p.mcache_len)
        1).trans (ite_eq_left history)
    refine receiveRpc_iwant_publish p c backoffMs pruneBackoffMs standing msgId validate now _
      peer m more peerGray peerGossip kept ?_
    rw [(Heartbeat.heartbeat_counts p c sel rank standing now _).2.2 (peer, msgId m), kept,
      Option.isSome_some, ite_eq_left rfl, counts]
    exact retry
  · -- The IHAVE keeps the seen cache and the topics that decide the delivery.
    rw [Router.receiveRpc_delivered_eq, seen, joined']
    simp [publisherGray, fresh, joined, valid, List.zipIdx_cons]

end EthLib.Networking.Proofs.Gossip.Steps
