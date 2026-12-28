module

public import EthLib.Networking.Proofs.Gossip.Router

/-!
# Proofs: joining and leaving a topic, and publishing

What a join, a leave and a publish send, and how they change the router state.

Each result holds for every choice of peers, standing and message ID that a client passes.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Membership

open EthLib.Networking.Gossip


/-- A topic that is filtered out of a map has no peers. -/
private theorem peersOf_filter (m : List (String × List PeerId)) (t : String) :
    peersOf (m.filter (·.1 != t)) t = [] := by
  simp only [peersOf, List.lookup_filter_bne_self, Option.getD_none]

/-- Publishing to peers keeps the seen cache, the explicit peers, the counts and the cache. -/
theorem publishPeers_keep (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (now : Nat) (topic : String) (s : RouterState) :
    (publishPeers p c sel standing now topic s).1.seen = s.seen ∧
      (publishPeers p c sel standing now topic s).1.explicit = s.explicit ∧
      (publishPeers p c sel standing now topic s).1.counts = s.counts ∧
      (publishPeers p c sel standing now topic s).1.mcache = s.mcache := by
  unfold publishPeers
  by_cases h1 : c.floodPublish = true
  · simp [h1]
  · by_cases h2 : topic ∈ s.topics
    · simp [h1, h2]
    · simp [h1, h2]

/-- A peer that a publish picks is not explicit and not below the publish threshold. -/
private theorem publishPeers_mem (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (now : Nat) (topic : String) (s : RouterState) {q : PeerId}
    (hq : q ∈ (publishPeers p c sel standing now topic s).2) :
    q ∉ s.explicit ∧ (standing q).belowPublish = false := by
  unfold publishPeers at hq
  by_cases h1 : c.floodPublish = true
  · simp [h1] at hq
    rcases hq with ⟨-, h⟩ | ⟨-, h, -⟩ <;> exact h
  · by_cases h2 : topic ∈ s.topics
    · simp [h1, h2] at hq
      simpa using hq.2
    · simp [h1, h2] at hq
      simpa using hq.2

variable (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
  (standing : PeerId → Standing) (msgId : Message → MessageId) (now : Nat) (topic : String)
  (s : RouterState)

/-- Joining a new topic sends one GRAFT per peer of its new mesh, in the mesh order.

It names the arrival of each of them in the mesh for the score, and does nothing else. -/
theorem join_out (h : topic ∉ s.topics) :
    (join p sel standing now topic s).2 =
      { control := (peersOf (join p sel standing now topic s).1.mesh topic).map
          (·, graftOf topic)
        events := (peersOf (join p sel standing now topic s).1.mesh topic).map
          (·, .graft topic) } := by
  simp only [join, h, ↓reduceIte, Router.peersOf_setPeers]

/-- The mesh of a newly joined topic has at most the target number of peers.

It needs a lawful choice. -/
theorem join_mesh_length (hsel : sel.Lawful) (h : topic ∉ s.topics) :
    (peersOf (join p sel standing now topic s).1.mesh topic).length ≤ p.D := by
  simp only [join, h, ↓reduceIte, Router.peersOf_setPeers]
  have h1 := (hsel p.D ((subscribedFanout s topic (peersOf s.fanout topic)).filter
    (graftable standing now s topic))).2
  have h2 := (hsel (p.D - (sel p.D ((subscribedFanout s topic (peersOf s.fanout topic)).filter
    (graftable standing now s topic))).length) ((topicPeers s topic).filter fun q =>
      graftable standing now s topic q && decide (q ∉ sel p.D ((subscribedFanout s topic
        (peersOf s.fanout topic)).filter (graftable standing now s topic))))).2
  rw [List.length_append]
  omega

/-- Each peer of the mesh of a newly joined topic is one that the node could GRAFT before.

It needs a lawful choice. -/
theorem join_graftable (hsel : sel.Lawful) (h : topic ∉ s.topics) {q : PeerId}
    (hq : q ∈ peersOf (join p sel standing now topic s).1.mesh topic) :
    graftable standing now s topic q = true := by
  simp only [join, h, ↓reduceIte, Router.peersOf_setPeers] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have := ((hsel _ _).1.subset hq)
    exact (List.mem_filter.mp this).2
  · have := ((hsel _ _).1.subset hq)
    have := (List.mem_filter.mp this).2
    simpa using (Bool.and_eq_true_iff.mp this).1

/-- Each peer of the mesh of a newly joined topic announces that topic.

It needs a lawful choice. -/
theorem join_mesh_topicPeers (hsel : sel.Lawful) (h : topic ∉ s.topics) {q : PeerId}
    (hq : q ∈ peersOf (join p sel standing now topic s).1.mesh topic) : q ∈ topicPeers s topic := by
  simp only [join, h, ↓reduceIte, Router.peersOf_setPeers] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have := List.mem_filter.mp ((hsel _ _).1.subset hq)
    simpa using (List.mem_filter.mp this.1).2
  · exact (List.mem_filter.mp ((hsel _ _).1.subset hq)).1

/-- Joining a topic keeps each mesh free of a repeated peer.

It needs a lawful choice, and no mesh holding a peer twice before.

It also needs the fanout of the topic, and the peers that announced it, to list each peer once. -/
theorem join_mesh_nodup (hsel : sel.Lawful) (hf : (peersOf s.fanout topic).Nodup)
    (ht : (topicPeers s topic).Nodup) (h : ∀ t, (peersOf s.mesh t).Nodup) (t : String) :
    (peersOf (join p sel standing now topic s).1.mesh t).Nodup := by
  by_cases hj : topic ∈ s.topics
  · simpa [join, hj] using h t
  · simp only [join, hj, ↓reduceIte, Router.peersOf_setPeers]
    split
    · rw [List.nodup_append]
      refine ⟨(hsel _ _).1.nodup ((hf.filter _).filter _), (hsel _ _).1.nodup (ht.filter _),
        fun a ha b hb hab => ?_⟩
      subst hab
      have := (List.mem_filter.mp ((hsel _ _).1.subset hb)).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2 ha
    · exact h t

/-- Joining a topic keeps each fanout free of a repeated peer.

It needs no fanout holding a peer twice before. -/
theorem join_fanout_nodup (h : ∀ t, (peersOf s.fanout t).Nodup) (t : String) :
    (peersOf (join p sel standing now topic s).1.fanout t).Nodup := by
  by_cases hj : topic ∈ s.topics
  · simpa [join, hj] using h t
  · simp only [join, hj, ↓reduceIte]
    by_cases e : t = topic
    · subst e
      rw [peersOf_filter]
      exact List.nodup_nil
    · rw [Router.peersOf_filter_ne _ e]
      exact h t

/-- Joining a topic keeps the topics of the peers. -/
theorem join_peerTopics : (join p sel standing now topic s).1.peerTopics = s.peerTopics := by
  unfold join
  split <;> rfl

/-- Joining a topic keeps the explicit peers. -/
theorem join_explicit_eq : (join p sel standing now topic s).1.explicit = s.explicit := by
  unfold join
  split <;> rfl

/-- If no explicit peer is in a mesh before a join, none is after it.

It needs a lawful choice. -/
theorem join_explicit (hsel : sel.Lawful) (h : ∀ t, ∀ q ∈ peersOf s.mesh t, q ∉ s.explicit) :
    ∀ t, ∀ q ∈ peersOf (join p sel standing now topic s).1.mesh t,
      q ∉ (join p sel standing now topic s).1.explicit := by
  intro t q hq
  rw [join_explicit_eq]
  by_cases hj : topic ∈ s.topics
  · simp only [join, hj, ↓reduceIte] at hq
    exact h t q hq
  · by_cases e : t = topic
    · subst e
      have hg := join_graftable p sel standing now t s hsel hj hq
      simp only [graftable, Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1.1
    · simp only [join, hj, ↓reduceIte, Router.peersOf_setPeers, e] at hq
      exact h t q hq

/-- Leaving a joined topic sends a PRUNE with the unsubscribe backoff to each of its mesh peers.

It names the departure of each of them from the mesh for the score, and does nothing else. -/
theorem leave_out (h : topic ∈ s.topics) :
    (leave c now topic s).2 =
      { control := (peersOf s.mesh topic).map (·, pruneOf topic c.unsubscribeBackoffS)
        events := (peersOf s.mesh topic).map (·, .prune topic) } := by
  simp only [leave, h, not_true_eq_false, ↓reduceIte]

/-- After leaving a topic, the topic is not joined. -/
theorem leave_topics : topic ∉ (leave c now topic s).1.topics := by
  by_cases h : topic ∈ s.topics
  · simp only [leave, h, not_true_eq_false, ↓reduceIte]
    simp
  · simp only [leave, h, not_false_eq_true, ↓reduceIte]

/-- After leaving a topic, its mesh is empty. -/
theorem leave_mesh (h : topic ∈ s.topics) : peersOf (leave c now topic s).1.mesh topic = [] := by
  simp only [leave, h, not_true_eq_false, ↓reduceIte]
  exact peersOf_filter _ _

/-- After leaving a topic, this node waits at least the unsubscribe backoff to GRAFT an old peer.
-/
theorem leave_backoff (h : topic ∈ s.topics) {q : PeerId} (hq : q ∈ peersOf s.mesh topic) :
    now + c.unsubscribeBackoffS.toNat * 1000 ≤
      backoffEnd (leave c now topic s).1.backoff topic q := by
  simp only [leave, h, not_true_eq_false, ↓reduceIte]
  exact Router.backoffEnd_fold_mem _ _ _ _ hq _

/-- Leaving a topic keeps each mesh free of a repeated peer.

It needs no mesh to hold a peer twice before. -/
theorem leave_mesh_nodup (h : ∀ t, (peersOf s.mesh t).Nodup) (t : String) :
    (peersOf (leave c now topic s).1.mesh t).Nodup := by
  by_cases hj : topic ∈ s.topics
  · by_cases e : t = topic
    · subst e
      rw [leave_mesh _ _ _ _ hj]
      exact List.nodup_nil
    · simp only [leave, hj, not_true_eq_false, ↓reduceIte]
      rw [Router.peersOf_filter_ne _ e]
      exact h t
  · simpa [leave, hj] using h t

/-- Leaving a topic keeps the fanout. -/
theorem leave_fanout : (leave c now topic s).1.fanout = s.fanout := by
  unfold leave
  split <;> rfl

/-- Leaving a topic keeps the topics of the peers. -/
theorem leave_peerTopics : (leave c now topic s).1.peerTopics = s.peerTopics := by
  unfold leave
  split <;> rfl

/-- Leaving a topic keeps the explicit peers. -/
theorem leave_explicit_eq : (leave c now topic s).1.explicit = s.explicit := by
  unfold leave
  split <;> rfl

/-- If no explicit peer is in a mesh before a leave, none is after it. -/
theorem leave_explicit (h : ∀ t, ∀ q ∈ peersOf s.mesh t, q ∉ s.explicit) :
    ∀ t, ∀ q ∈ peersOf (leave c now topic s).1.mesh t, q ∉ (leave c now topic s).1.explicit := by
  intro t q hq
  rw [leave_explicit_eq]
  by_cases hj : topic ∈ s.topics
  · by_cases e : t = topic
    · subst e
      rw [leave_mesh _ _ _ _ hj] at hq
      simp at hq
    · simp only [leave, hj, not_true_eq_false, ↓reduceIte] at hq
      rw [Router.peersOf_filter_ne _ e] at hq
      exact h t q hq
  · simp only [leave, hj, not_false_eq_true, ↓reduceIte] at hq
    exact h t q hq

/-- A publish keeps every mesh, the topics of the peers and the explicit peers. -/
private theorem publish_fields {m : Message} :
    (publish p c sel standing msgId now m s).1.mesh = s.mesh ∧
    (publish p c sel standing msgId now m s).1.peerTopics = s.peerTopics ∧
    (publish p c sel standing msgId now m s).1.explicit = s.explicit := by
  unfold publish publishPeers
  by_cases hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true
  · simp [hn]
  · by_cases h1 : c.floodPublish = true
    · simp [hn, h1]
    · by_cases h2 : m.topic ∈ s.topics
      · simp [hn, h1, h2]
      · simp [hn, h1, h2]

/-- A publish keeps every mesh. -/
theorem publish_mesh {m : Message} :
    (publish p c sel standing msgId now m s).1.mesh = s.mesh :=
  (publish_fields p c sel standing msgId now s).1

/-- A publish keeps the topics of the peers. -/
theorem publish_peerTopics {m : Message} :
    (publish p c sel standing msgId now m s).1.peerTopics = s.peerTopics :=
  (publish_fields p c sel standing msgId now s).2.1

/-- A publish keeps the explicit peers. -/
theorem publish_explicit_eq {m : Message} :
    (publish p c sel standing msgId now m s).1.explicit = s.explicit :=
  (publish_fields p c sel standing msgId now s).2.2

/-- Choosing the peers of a publish keeps each fanout free of a repeated peer.

It needs a lawful choice, and no fanout holding a peer twice before.

It also needs the peers that announced the topic to appear once each. -/
private theorem publishPeers_fanout_nodup (hsel : sel.Lawful)
    (ht : (topicPeers s topic).Nodup) (h : ∀ t, (peersOf s.fanout t).Nodup) (t : String) :
    (peersOf (publishPeers p c sel standing now topic s).1.fanout t).Nodup := by
  unfold publishPeers
  by_cases h1 : c.floodPublish = true
  · simpa [h1] using h t
  · by_cases h2 : topic ∈ s.topics
    · simpa [h1, h2] using h t
    · have hq : (subscribedFanout s topic (peersOf s.fanout topic)).Nodup := (h topic).filter _
      generalize subscribedFanout s topic (peersOf s.fanout topic) = q at hq ⊢
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Router.peersOf_setPeers]
      split
      · cases q with
        | nil => exact (hsel _ _).1.nodup (ht.filter _)
        | cons a l => exact hq
      · exact h t

/-- A publish keeps each fanout free of a repeated peer.

It needs a lawful choice, and no fanout holding a peer twice before.

It also needs the peers that announced the topic of the message to appear once each. -/
theorem publish_fanout_nodup (hsel : sel.Lawful) {m : Message} (ht : (topicPeers s m.topic).Nodup)
    (h : ∀ t, (peersOf s.fanout t).Nodup) (t : String) :
    (peersOf (publish p c sel standing msgId now m s).1.fanout t).Nodup := by
  by_cases hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true
  · simpa [publish, hn] using h t
  · have hn' : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false := by simpa using hn
    simp only [publish, hn', Bool.false_eq_true, ↓reduceIte]
    exact publishPeers_fanout_nodup p c sel standing now m.topic
      { s with seen := s.seen.insert now (msgId m), mcache := s.mcache.put (msgId m) m } hsel ht h t

/-- The fanout of a topic after a publish to it, from the cached peers that still announce it. -/
private theorem publish_fanout_eq {m : Message}
    -- The message ID is not in the seen cache.
    (hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false)
    -- Flood publishing is off.
    (hf : c.floodPublish = false)
    -- The node has not joined the topic of the message.
    (ht : m.topic ∉ s.topics) :
    -- The fanout of the topic after the publish depends on the cached peers that still announce it.
    peersOf (publish p c sel standing msgId now m s).1.fanout m.topic =
      match subscribedFanout s m.topic (peersOf s.fanout m.topic) with
      -- With none of them, it chooses up to the target among the eligible peers of the topic.
      | [] => sel p.D ((topicPeers s m.topic).filter fun q =>
          q ∉ s.explicit && !(standing q).belowPublish)
      -- Otherwise it is those cached peers.
      | peers => peers := by
  simp only [publish, hn, publishPeers, hf, ht, Bool.false_eq_true, ↓reduceIte,
    Router.peersOf_setPeers]
  rfl

/-- A publish to the fanout keeps exactly the cached peers that still announce the topic.

It needs a message not in the seen cache, a topic not joined and flood publishing off.

It also needs one of those cached peers. -/
theorem publish_fanout_cached {m : Message}
    (hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false)
    (hf : c.floodPublish = false) (ht : m.topic ∉ s.topics)
    (hc : subscribedFanout s m.topic (peersOf s.fanout m.topic) ≠ []) :
    peersOf (publish p c sel standing msgId now m s).1.fanout m.topic =
      subscribedFanout s m.topic (peersOf s.fanout m.topic) := by
  rw [publish_fanout_eq p c sel standing msgId now s hn hf ht]
  generalize subscribedFanout s m.topic (peersOf s.fanout m.topic) = cached at hc ⊢
  cases cached with
  | nil => exact absurd rfl hc
  | cons _ _ => rfl

/-- With no cached peer that still announces the topic, a publish to the fanout fills it. -/
theorem publish_fanout_fill
    -- The choice of peers is lawful: an ordered sublist of the asked length, or all candidates.
    (hsel : sel.Lawful) {m : Message}
    -- The message ID is not in the seen cache.
    (hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false)
    -- Flood publishing is off.
    (hf : c.floodPublish = false)
    -- The node has not joined the topic of the message.
    (ht : m.topic ∉ s.topics)
    -- No cached fanout peer of the topic still announces it.
    (hc : subscribedFanout s m.topic (peersOf s.fanout m.topic) = []) :
    -- The eligible peers of the topic are neither explicit nor below the publish threshold.
    let eligible := (topicPeers s m.topic).filter fun q =>
      q ∉ s.explicit && !(standing q).belowPublish
    -- The fanout of the topic after the publish.
    let after := peersOf (publish p c sel standing msgId now m s).1.fanout m.topic
    -- The fanout takes eligible peers in their order.
    after.Sublist eligible ∧
    -- It takes as many as the target, or all of them if fewer.
    after.length = min p.D eligible.length := by
  intro eligible after
  simp only [after, publish_fanout_eq p c sel standing msgId now s hn hf ht, hc]
  exact hsel _ _

/-- The peers that a publish to the fanout sends the message to. -/
theorem publish_forward_fanout {m : Message}
    -- The message ID is not in the seen cache.
    (hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false)
    -- Flood publishing is off.
    (hf : c.floodPublish = false)
    -- The node has not joined the topic of the message.
    (ht : m.topic ∉ s.topics) (q : PeerId) :
    -- The publish forwards the message to the peer `q` exactly when the facts below hold.
    (q, m) ∈ (publish p c sel standing msgId now m s).2.forward ↔
      -- The peer is explicit, or in the resulting fanout and not below the publish threshold.
      (q ∈ s.explicit ∨ q ∈ peersOf (publish p c sel standing msgId now m s).1.fanout m.topic ∧
        (standing q).belowPublish = false) ∧
      -- It gets no partial messages on the topic.
      getsPartial c s q m.topic = false := by
  have hfwd : (publish p c sel standing msgId now m s).2.forward =
      (((peersOf (publish p c sel standing msgId now m s).1.fanout m.topic).filter
        (fun q => q ∉ s.explicit && !(standing q).belowPublish) ++ s.explicit).filter
          fun q => !getsPartial c s q m.topic).map (·, m) := by
    rw [publish_fanout_eq p c sel standing msgId now s hn hf ht]
    simp only [publish, hn, publishPeers, hf, ht, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hfwd]
  by_cases hx : q ∈ s.explicit
  · simp [hx]
  · simp only [hx, List.mem_map, List.mem_filter, List.mem_append, Prod.mk.injEq, and_true,
      exists_eq_right, decide_not, decide_false, Bool.not_false, Bool.true_and,
      Bool.not_eq_eq_eq_not, or_false, false_or]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- The peers that a publish to the fanout lists for partial messages, with the topic. -/
theorem publish_partialForward_fanout {m : Message}
    -- The message ID is not in the seen cache.
    (hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false)
    -- Flood publishing is off.
    (hf : c.floodPublish = false)
    -- The node has not joined the topic of the message.
    (ht : m.topic ∉ s.topics) (q : PeerId) :
    -- The publish lists the peer `q` for partial messages exactly when the facts below hold.
    (q, m.topic) ∈ (publish p c sel standing msgId now m s).2.partialForward ↔
      -- The peer is explicit, or in the resulting fanout and not below the publish threshold.
      (q ∈ s.explicit ∨ q ∈ peersOf (publish p c sel standing msgId now m s).1.fanout m.topic ∧
        (standing q).belowPublish = false) ∧
      -- It gets partial messages on the topic.
      getsPartial c s q m.topic = true := by
  have hfwd : (publish p c sel standing msgId now m s).2.partialForward =
      (((peersOf (publish p c sel standing msgId now m s).1.fanout m.topic).filter
        (fun q => q ∉ s.explicit && !(standing q).belowPublish) ++ s.explicit).filter
          fun q => getsPartial c s q m.topic).map (·, m.topic) := by
    rw [publish_fanout_eq p c sel standing msgId now s hn hf ht]
    simp only [publish, hn, publishPeers, hf, ht, Bool.false_eq_true, ↓reduceIte, Bool.not_not]
    rfl
  rw [hfwd]
  by_cases hx : q ∈ s.explicit
  · simp [hx]
  · simp [hx]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩

/-- A publish forwards only the message it publishes. -/
theorem publish_forward_message {m m' : Message} {q : PeerId}
    (h : (q, m') ∈ (publish p c sel standing msgId now m s).2.forward) : m' = m := by
  by_cases hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true
  · simp [publish, hn] at h
  · have hn' : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false := by simpa using hn
    simp only [publish, hn', Bool.false_eq_true, ↓reduceIte, List.mem_map] at h
    obtain ⟨x, -, hxe⟩ := h
    exact (Prod.mk.inj hxe).2.symm

/-- A published message goes only to explicit peers, and to peers not below the publish threshold.
-/
theorem publish_forward_peer {m m' : Message} {q : PeerId}
    (h : (q, m') ∈ (publish p c sel standing msgId now m s).2.forward) :
    q ∈ s.explicit ∨ (standing q).belowPublish = false := by
  by_cases hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true
  · simp [publish, hn] at h
  · have hn' : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false := by simpa using hn
    simp only [publish, hn', Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter,
      List.mem_append] at h
    obtain ⟨x, ⟨hx, -⟩, hxe⟩ := h
    obtain ⟨rfl, -⟩ := Prod.mk.inj hxe
    rcases hx with hx | hx
    · exact Or.inr (publishPeers_mem p c sel standing now _ _ hx).2
    · left
      rw [(publishPeers_keep p c sel standing now _ _).2.1] at hx
      exact hx

/-- With flood publishing, a new message goes to each mesh peer and announcing peer of its topic. -/
theorem publish_flood {m : Message}
    -- Flood publishing is on.
    (hf : c.floodPublish = true)
    -- The message ID is not in the seen cache.
    (hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false) {q : PeerId}
    -- The peer is in the mesh of the topic, or announced the topic.
    (hq : q ∈ peersOf s.mesh m.topic ∨ q ∈ topicPeers s m.topic)
    -- The peer is not below the publish threshold.
    (hb : (standing q).belowPublish = false)
    -- The peer gets full messages on the topic, not partial ones.
    (hg : getsPartial c s q m.topic = false) :
    -- The publish forwards the message to the peer.
    (q, m) ∈ (publish p c sel standing msgId now m s).2.forward := by
  simp only [publish, hn, Bool.false_eq_true, ↓reduceIte, publishPeers, hf]
  simp only [List.mem_map, List.mem_append, List.mem_filter]
  by_cases hx : q ∈ s.explicit
  · exact ⟨q, ⟨Or.inr hx, by simp [hg]⟩, rfl⟩
  · refine ⟨q, ⟨Or.inl ⟨?_, by simp [hx, hb]⟩, by simp [hg]⟩, rfl⟩
    by_cases hm : q ∈ peersOf s.mesh m.topic
    · exact Or.inl hm
    · exact Or.inr ⟨hq.resolve_left hm, by simpa using hm⟩

/-- A published message goes to no peer that gets partial messages on its topic. -/
theorem publish_forward_full {m : Message} {x : PeerId × Message}
    (h : x ∈ (publish p c sel standing msgId now m s).2.forward) :
    -- The partial message extension lets that peer get the parts instead.
    getsPartial c s x.1 m.topic = false := by
  simp only [publish] at h
  cases hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m)
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter] at h
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := h
    simpa using hq
  · simp [hn] at h

/-- Each peer that a publish lists for partial messages gets them on the topic of the message. -/
theorem publish_partialForward {m : Message} {x : PeerId × String}
    (h : x ∈ (publish p c sel standing msgId now m s).2.partialForward) :
    x.2 = m.topic ∧ getsPartial c s x.1 m.topic = true := by
  simp only [publish] at h
  cases hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m)
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter] at h
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := h
    exact ⟨rfl, by simpa using hq⟩
  · simp [hn] at h

/-- Once this node publishes a new message, no later RPC forwards or delivers a message with its ID.
-/
theorem publish_receiveRpc {m : Message}
    -- The message ID is not in the seen cache.
    (hn : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false)
    -- Any RPCs may come between, with any sender, parameters, choices, message ID and validation.
    (steps : List (RouterState → RouterState))
    -- The steps between are received RPCs, and no other step of the router.
    (hsteps : ∀ f ∈ steps, ∃ (p' : GossipsubParameters) (c' : ClientChoices)
      (backoffMs' pruneBackoffMs' : Nat)
      (standing' : PeerId → Standing) (msgId' : Message → MessageId)
      (validate' : Message → ValidationResult) (now' : Nat) (src' : PeerId) (rpc' : Rpc),
      f = fun r => (receiveRpc p' c' backoffMs' pruneBackoffMs' standing' msgId' validate' now'
        src' rpc' r).1)
    {s' : RouterState}
    -- The state `s'` is the one after the publish and then those steps.
    (hs' : s' = steps.foldl (fun r f => f r) (publish p c sel standing msgId now m s).1)
    -- The last RPC has the parameters and message ID function of the publish, and any others.
    (c' : ClientChoices) (backoffMs pruneBackoffMs : Nat) (standing' : PeerId → Standing)
    (validate : Message → ValidationResult) (now' : Nat) (src : PeerId) (rpc : Rpc)
    -- It comes less than the lifetime of the seen cache after the publish.
    (ht : now' < now + p.seen_ttl * 1000)
    -- The message `m'` has the ID of `m`, for any peer `q`.
    {q : PeerId} {m' : Message} (hid : msgId m' = msgId m) :
    -- The last RPC does not forward `m'` to `q`, as gossipsub v1.0 asks of a node's own message.
    (q, m') ∉ (receiveRpc p c' backoffMs pruneBackoffMs standing' msgId validate now' src rpc
        s').2.forward ∧
      -- It does not deliver `m'` either.
      m' ∉ (receiveRpc p c' backoffMs pruneBackoffMs standing' msgId validate now' src rpc
        s').2.delivered := by
  have hs : (publish p c sel standing msgId now m s).1.seen = s.seen.insert now (msgId m) := by
    simp only [publish, hn, Bool.false_eq_true, ↓reduceIte]
    exact (publishPeers_keep p c sel standing now m.topic _).1
  have he : (publish p c sel standing msgId now m s).1.seen.Holds (msgId m) now := by
    rw [hs]; exact Cache.holds_insert _ _ _
  have he' : s'.seen.Holds (msgId m) now := by
    rw [hs']
    exact Router.foldl_inv steps (fun r : RouterState => r.seen.Holds (msgId m) now)
      (fun r f => f r) (fun r f hf hr => by
        obtain ⟨p', c'', b', pb', st', mi', v', n', sr', r', rfl⟩ := hsteps f hf
        exact Router.receiveRpc_seen p' c'' b' pb' st' mi' v' n' sr' r' r hr) he
  exact Router.receiveRpc_seen_skip p c' backoffMs pruneBackoffMs standing' msgId validate now' src
    rpc _ he' ht hid

/-- The peers of a topic after the peers of every topic are filtered. -/
private theorem peersOf_map_filter (m : List (String × List PeerId)) (f : PeerId → Bool)
    (t : String) :
    peersOf (m.map fun e => (e.1, e.2.filter f)) t = (peersOf m t).filter f := by
  unfold peersOf
  induction m with
  | nil => rfl
  | cons x m ih =>
    obtain ⟨a, b⟩ := x
    by_cases h : t = a
    · subst h; simp [List.lookup]
    · have : (t == a) = false := by simpa using h
      simp [List.lookup, this, ih]

/-- A peer that disconnects is in no mesh after. -/
theorem disconnect_mesh (q : PeerId) (s : RouterState) (t : String) :
    q ∉ peersOf (disconnect q s).1.mesh t := by
  simp [disconnect, peersOf_map_filter]

/-- A peer that disconnects has no recorded extensions after, so its next RPC is a first one. -/
theorem disconnect_peerExtensions_lookup_self (q : PeerId) (s : RouterState) :
    (disconnect q s).1.peerExtensions.lookup q = none :=
  List.lookup_filter_bne_self s.peerExtensions q

/-- A disconnection keeps the recorded extensions of every other peer. -/
theorem disconnect_peerExtensions_lookup_ne {q q' : PeerId} (s : RouterState) (h : q' ≠ q) :
    (disconnect q s).1.peerExtensions.lookup q' = s.peerExtensions.lookup q' :=
  List.lookup_filter_bne_of_ne s.peerExtensions h

/-- A disconnection keeps at most one entry per peer in the recorded extensions. -/
theorem disconnect_peerExtensions_nodup (q : PeerId) {s : RouterState}
    (h : (s.peerExtensions.map (·.1)).Nodup) :
    ((disconnect q s).1.peerExtensions.map (·.1)).Nodup :=
  h.sublist ((List.filter_sublist).map _)

/-- A peer that disconnects is named as leaving each mesh that held it, for the score. -/
theorem disconnect_prune_event {q : PeerId} {s : RouterState} {t : String}
    (h : q ∈ peersOf s.mesh t) : (q, .prune t) ∈ (disconnect q s).2.events := by
  unfold peersOf at h
  cases hl : s.mesh.lookup t with
  | none => simp [hl] at h
  | some ps =>
    simp only [hl, Option.getD_some] at h
    have hm : (t, ps) ∈ s.mesh := by
      obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hl
      rw [e]; simp
    simp only [disconnect, List.mem_map, List.mem_filter]
    exact ⟨(t, ps), ⟨hm, by simpa using h⟩, rfl⟩

/-- A disconnection names only departures of its peer, from mesh entries that hold it. -/
theorem disconnect_events {q : PeerId} {s : RouterState} {e : PeerId × ScoreEvent}
    (h : e ∈ (disconnect q s).2.events) :
    ∃ t ps, (t, ps) ∈ s.mesh ∧ q ∈ ps ∧ e = (q, .prune t) := by
  simp only [disconnect, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨⟨t, ps⟩, ⟨hm, hq⟩, rfl⟩ := h
  exact ⟨t, ps, hm, hq, rfl⟩

/-- The choice of the first candidates is lawful, so every result holds for it. -/
theorem Select.first_lawful : Select.first.Lawful := fun n l =>
  ⟨List.take_sublist n l, by simp [Select.first, List.length_take]⟩

end EthLib.Networking.Proofs.Gossip.Membership
