module

public import EthLib.Networking.Proofs.Gossip.Heartbeat
public import EthLib.Networking.Proofs.Gossip.Membership

/-!
# Proofs: the lists of peers along the steps of the gossipsub router

A run is a list of steps, each a received RPC, a join, a leave, a publish or a heartbeat.

The steps of `RouterStep` use a lawful choice for each join, publish and heartbeat.

After an IDONTWANT within the cap, the peer gets no relayed message of its ID for the seen lifetime.

This holds along steps whose heartbeats come within that lifetime.

After an RPC forwards or delivers a message, no later RPC in the seen lifetime does so again.

This holds along the same steps, with disconnections too.

Along any steps, the extensions recorded for a peer stay those of its first RPC.

From a start with one entry per peer, the record keeps one entry per peer.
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
  rw [List.foldl_append, ← hs] <;> rfl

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

/-- A step that keeps an IDONTWANT recorded at a time: any RPC, join, leave or publish.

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

/-- After an RPC forwards or delivers a message, no later RPC in the seen lifetime does so again.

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

end EthLib.Networking.Proofs.Gossip.Steps
