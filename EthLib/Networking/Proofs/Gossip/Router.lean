module

public import EthLib.Base.Proofs.List
public import EthLib.Networking.Gossip.Router
public import EthLib.Networking.Proofs.Gossip.Cache
import EthLib.Networking.Proofs.Gossip.Rpc
import Batteries.Data.List.Lemmas

/-!
# Proofs: the gossipsub router on a received RPC

What one received RPC forwards, delivers and answers, and how it changes the router state.

Each result holds for every standing, message ID and validation that a client passes.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Router

open EthLib.Networking.Gossip

/-- A property of a left fold holds at the end when each step preserves it. -/
theorem foldl_inv {α β : Type} (l : List α) (P : β → Prop) (f : β → α → β)
    (h : ∀ b a, a ∈ l → P b → P (f b a)) {b : β} (hb : P b) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x l ih =>
    exact ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) (h b x List.mem_cons_self hb)

/-- Looking a topic up after another topic is filtered out of a map. -/
theorem peersOf_filter_ne (m : List (String × List PeerId)) {t t' : String} (hne : t' ≠ t) :
    peersOf (m.filter (·.1 != t)) t' = peersOf m t' := by
  simp only [peersOf, List.lookup_filter_bne_of_ne m hne]

/-- Looking a topic up after its peers are replaced. -/
theorem peersOf_setPeers (m : List (String × List PeerId)) (t t' : String)
    (ps : List PeerId) :
    peersOf (setPeers m t ps) t' = if t' = t then ps else peersOf m t' := by
  by_cases h : t' = t
  · subst h; simp [peersOf, setPeers]
  · simp only [h, ↓reduceIte]
    rw [← peersOf_filter_ne m h]
    have : (t' == t) = false := by simpa using h
    simp [peersOf, setPeers, List.lookup, this]

/-- Looking a backoff up after one end is replaced. -/
theorem backoffEnd_setBackoff (b : List ((String × PeerId) × Nat)) (t t' : String)
    (p p' : PeerId) (e : Nat) :
    backoffEnd (setBackoff b t p e) t' p' = if t' = t ∧ p' = p then e else backoffEnd b t' p' := by
  unfold backoffEnd setBackoff
  by_cases h : t' = t ∧ p' = p
  · obtain ⟨rfl, rfl⟩ := h; simp [List.lookup]
  · have hne : (t', p') ≠ (t, p) := by simpa [Prod.ext_iff] using h
    have : ((t', p') == (t, p)) = false := by simpa using hne
    simp [List.lookup, h, List.lookup_filter_bne_of_ne b hne, this]

/-- Looking a count up after it is replaced. -/
theorem countOf_setCount_self {α : Type} [BEq α] [LawfulBEq α] (l : List (α × Nat)) (k : α)
    (n : Nat) : countOf (setCount l k n) k = n := by
  simp [countOf, setCount]

/-- Looking a count up after another count is replaced. -/
theorem countOf_setCount_ne {α : Type} [BEq α] [LawfulBEq α] (l : List (α × Nat)) {k k' : α}
    (n : Nat) (h : k' ≠ k) : countOf (setCount l k n) k' = countOf l k' := by
  have hne : (k' == k) = false := by simpa using h
  simp only [countOf, setCount, List.lookup, hne, List.lookup_filter_bne_of_ne l h]

/-- Looking a count up after the keys outside a set are dropped. -/
theorem countOf_filter {α : Type} [BEq α] [LawfulBEq α] (l : List (α × Nat)) (keep : α → Bool)
    (k : α) : countOf (l.filter fun e => keep e.1) k = if keep k then countOf l k else 0 := by
  unfold countOf
  induction l with
  | nil => split <;> rfl
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    by_cases ha : k = a
    · subst ha
      by_cases hk : keep k <;> simp [List.filter, List.lookup, hk, ih]
    · have hne : (k == a) = false := by simpa using ha
      by_cases hk : keep a <;> simp [List.filter, List.lookup, hk, hne, ih]

/-- Extending the backoffs of a list of peers on one topic never lowers any end. -/
theorem backoffEnd_fold_mono (t' : String) (ends : Nat) (l : List PeerId) (t : String)
    (q : PeerId) (b : List ((String × PeerId) × Nat)) :
    backoffEnd b t q ≤ backoffEnd (l.foldl (fun b q => extendBackoff b t' q ends) b) t q := by
  induction l generalizing b with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    refine Nat.le_trans ?_ (ih _)
    simp only [extendBackoff, backoffEnd_setBackoff]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      exact Nat.le_max_left _ _
    · exact Nat.le_refl _

/-- Extending the backoffs of a list of peers on a topic makes each end at least the given end. -/
theorem backoffEnd_fold_mem (t : String) (ends : Nat) (l : List PeerId) (q : PeerId)
    (hq : q ∈ l) (b : List ((String × PeerId) × Nat)) :
    ends ≤ backoffEnd (l.foldl (fun b q => extendBackoff b t q ends) b) t q := by
  induction l generalizing b with
  | nil => simp at hq
  | cons x l ih =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine Nat.le_trans ?_ (backoffEnd_fold_mono t ends l t q _)
      simp only [extendBackoff, backoffEnd_setBackoff, true_and, ↓reduceIte]
      exact Nat.le_max_right _ _
    · exact ih hq' _

/-- A subscription change keeps each peer listed at most once among the topics of the peers.

It needs each peer to be listed at most once before. -/
theorem applySubscription_nodup (src : PeerId) (pt : List (PeerId × List String)) (sub : SubOpts)
    (h : (pt.map (·.1)).Nodup) : ((applySubscription src pt sub).map (·.1)).Nodup := by
  simp only [applySubscription, List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, (List.filter_sublist.map _).nodup h⟩
  obtain ⟨e, he, hes⟩ := List.mem_map.1 hm
  have := (List.mem_filter.1 he).2
  simp [hes] at this

/-- The peers that announced a topic appear once each.

It needs each peer to be listed at most once among the topics of the peers. -/
theorem topicPeers_nodup {s : RouterState} (h : (s.peerTopics.map (·.1)).Nodup) (t : String) :
    (topicPeers s t).Nodup := by
  unfold topicPeers
  exact (List.filter_sublist.map _).nodup h

section Graft

variable (p : GossipsubParameters) (pruneBackoffS : UInt64) (backoffMs now : Nat) (src : PeerId)
  (negative : Bool) (s : RouterState) (out : RouterOutput) (g : Graft)

/-- The five cases of a GRAFT: three kinds of PRUNE, nothing, or a join. -/
private theorem graft_cases :
    -- First case: the sender is explicit.
    (src ∈ s.explicit ∧
      -- The state stays, and a PRUNE with no backoff answers.
      receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g =
      (s, { out with control := out.control ++ [(src, pruneOf g.topicId 0)] })) ∨
    -- Second case: the sender is not explicit.
    (src ∉ s.explicit ∧
      -- The topic is joined.
      g.topicId ∈ s.topics ∧
      -- The backoff of the sender for the topic ends after now.
      now < backoffEnd s.backoff g.topicId src ∧
      -- The sender leaves the mesh and its backoff grows; a PRUNE answers, and events are named.
      receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g =
      ({ s with
          mesh := setPeers s.mesh g.topicId ((peersOf s.mesh g.topicId).filter (· != src))
          backoff := setBackoff s.backoff g.topicId src
            (backoffEnd s.backoff g.topicId src + backoffMs) },
        { out with
          control := out.control ++ [(src, pruneOf g.topicId
            (remainingSeconds now (backoffEnd s.backoff g.topicId src + backoffMs)))]
          events := out.events ++ (src, .graftInBackoff g.topicId) ::
            if src ∈ peersOf s.mesh g.topicId then [(src, .prune g.topicId)] else [] })) ∨
    -- Third case: the sender is not explicit.
    (src ∉ s.explicit ∧
      -- The topic is not joined, or the sender is out of its backoff and already in the mesh.
      (g.topicId ∉ s.topics ∨
        (¬ now < backoffEnd s.backoff g.topicId src ∧ src ∈ peersOf s.mesh g.topicId)) ∧
      -- The GRAFT changes neither the state nor the output.
      receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g = (s, out)) ∨
    -- Fourth case: the sender is not explicit.
    (src ∉ s.explicit ∧
      -- The topic is joined.
      g.topicId ∈ s.topics ∧
      -- The backoff of the sender for the topic ends at or before now.
      ¬ now < backoffEnd s.backoff g.topicId src ∧
      -- The sender is not in the mesh of the topic.
      src ∉ peersOf s.mesh g.topicId ∧
      -- The score of the sender is not negative.
      negative = false ∧
      -- The mesh holds fewer peers than the high bound, or the sender is outbound.
      ((peersOf s.mesh g.topicId).length < p.D_high ∨ src ∈ s.outbound) ∧
      -- The sender joins the end of the mesh, and the event of its GRAFT is named.
      receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g =
      ({ s with mesh := setPeers s.mesh g.topicId (peersOf s.mesh g.topicId ++ [src]) },
        { out with events := out.events ++ [(src, .graft g.topicId)] })) ∨
    -- Fifth case: the sender is not explicit.
    (src ∉ s.explicit ∧
      -- The topic is joined.
      g.topicId ∈ s.topics ∧
      -- The backoff of the sender for the topic ends at or before now.
      ¬ now < backoffEnd s.backoff g.topicId src ∧
      -- The sender is not in the mesh of the topic.
      src ∉ peersOf s.mesh g.topicId ∧
      -- The score of the sender is negative, or the mesh is at `D_hi` or above and it is inbound.
      (negative = true ∨ (p.D_high ≤ (peersOf s.mesh g.topicId).length ∧ src ∉ s.outbound)) ∧
      -- Its backoff ends at now plus the pruning backoff or later; a PRUNE carries that backoff.
      receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g =
      ({ s with
          backoff := extendBackoff s.backoff g.topicId src (now + pruneBackoffS.toNat * 1000) },
        { out with control := out.control ++ [(src, pruneOf g.topicId pruneBackoffS)] })) := by
  by_cases h1 : src ∈ s.explicit
  · exact Or.inl ⟨h1, by simp [receiveGraft, h1]⟩
  by_cases h2' : g.topicId ∉ s.topics
  · exact Or.inr (Or.inr (Or.inl ⟨h1, Or.inl h2', by simp [receiveGraft, h1, h2']⟩))
  have h2 : g.topicId ∈ s.topics := by simpa using h2'
  by_cases h3 : now < backoffEnd s.backoff g.topicId src
  · exact Or.inr (Or.inl ⟨h1, h2, h3, by simp [receiveGraft, h1, h2, h3]⟩)
  by_cases h4 : src ∈ peersOf s.mesh g.topicId
  · exact Or.inr (Or.inr (Or.inl ⟨h1, Or.inr ⟨h3, h4⟩, by simp [receiveGraft, h1, h2, h3, h4]⟩))
  by_cases h5 : negative = true ∨
      (p.D_high ≤ (peersOf s.mesh g.topicId).length ∧ src ∉ s.outbound)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5,
      by simp [receiveGraft, h1, h2, h3, h4, h5]⟩)))
  · obtain ⟨hn, hq⟩ := not_or.1 h5
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, by simpa using hn, ?_, ?_⟩)))
    · rcases Nat.lt_or_ge (peersOf s.mesh g.topicId).length p.D_high with h | h
      · exact Or.inl h
      · exact Or.inr (Classical.byContradiction fun h' => hq ⟨h, h'⟩)
    · simp [receiveGraft, h1, h2, h3, h4, h5]

/-- A GRAFT keeps the topics, the explicit and outbound peers, the cache and the other outputs. -/
private theorem graft_fields :
    -- The topics stay.
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.topics = s.topics ∧
    -- The explicit and the outbound peers stay.
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.explicit =
      s.explicit ∧
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.outbound =
      s.outbound ∧
    -- The message cache stays.
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.mcache = s.mcache ∧
    -- The forwards, the deliveries and the answers stay.
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).2.forward =
      out.forward ∧
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).2.delivered =
      out.delivered ∧
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).2.answers =
      out.answers ∧
    -- The seen cache stays.
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.seen = s.seen ∧
    -- The fanout stays.
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.fanout = s.fanout ∧
    -- The topics of the peers stay.
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.peerTopics =
      s.peerTopics := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> simp [h]

/-- A GRAFT keeps the control messages already sent. -/
private theorem graft_control_mono {x : PeerId × Control} (hx : x ∈ out.control) :
    x ∈ (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).2.control := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
    simp [h, hx]

/-- A GRAFT never shortens the backoff of its sender. -/
private theorem graft_backoff_mono (t : String) :
    backoffEnd s.backoff t src ≤
      backoffEnd (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.backoff t
        src := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩
  · simp [e]
  · rw [e]
    simp only [backoffEnd_setBackoff]
    by_cases h : t = g.topicId
    · subst h; simp
    · simp [h]
  · simp [e]
  · simp [e]
  · rw [e]
    by_cases h : t = g.topicId
    · subst h
      simp only [extendBackoff, backoffEnd_setBackoff, and_self, ↓reduceIte]
      exact Nat.le_max_left _ _
    · simp [extendBackoff, backoffEnd_setBackoff, h]

/-- A GRAFT adds new control messages that carry no IWANT. -/
private theorem graft_control_iwant {x : PeerId × Control}
    (hx : x ∈ (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).2.control) :
    x ∈ out.control ∨ x.2.iwant = [] := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · rw [h] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr rfl
  · rw [h] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr rfl
  · rw [h] at hx
    exact Or.inl hx
  · rw [h] at hx
    exact Or.inl hx
  · rw [h] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr rfl

/-- A GRAFT whose sender is out of its backoff for a topic keeps its mesh or extends it. -/
private theorem graft_step_sublist (t : String)
    (h : backoffEnd
      (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.backoff t src ≤ now) :
    (peersOf s.mesh t).Sublist
      (peersOf (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.mesh t) := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, e⟩ | ⟨_, _, h3, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩
  · simp [e]
  · rw [e] at h ⊢
    simp only [backoffEnd_setBackoff] at h
    by_cases ht : t = g.topicId
    · subst ht; simp at h; omega
    · simp [peersOf_setPeers, ht]
  · simp [e]
  · rw [e]
    simp only [peersOf_setPeers]
    by_cases ht : t = g.topicId
    · subst ht; simp
    · simp [ht]
  · simp [e]

/-- A GRAFT adds only its sender to a mesh, and only by the rules. -/
private theorem graft_step_mesh (t : String) :
    ∀ x ∈ peersOf (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.mesh t,
      x ∈ peersOf s.mesh t ∨ (x = src ∧ t = g.topicId ∧ g.topicId ∈ s.topics ∧ src ∉ s.explicit ∧
        backoffEnd s.backoff t src ≤ now ∧ negative = false ∧
        ((peersOf s.mesh t).length < p.D_high ∨ src ∈ s.outbound)) := by
  intro x hx
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨h1, h2, h3, h4, hn, h5, e⟩ | ⟨_, _, _, _, _, e⟩
  · left; simpa [e] using hx
  · left
    rw [e] at hx
    simp only [peersOf_setPeers] at hx
    by_cases ht : t = g.topicId
    · simp only [ht, ↓reduceIte, List.mem_filter] at hx
      rw [ht]; exact hx.1
    · simpa [ht] using hx
  · left; simpa [e] using hx
  · rw [e] at hx
    simp only [peersOf_setPeers] at hx
    by_cases ht : t = g.topicId
    · subst ht
      simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr ⟨rfl, rfl, h2, h1, by omega, hn, h5⟩
    · left; simpa [ht] using hx
  · left; simpa [e] using hx

/-- A GRAFT keeps each mesh free of a repeated peer.

It needs no mesh to hold a peer twice before the GRAFT. -/
private theorem graft_step_nodup (h : ∀ t, (peersOf s.mesh t).Nodup) (t : String) :
    (peersOf (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.mesh t).Nodup
    := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, h4, _, _, e⟩ | ⟨_, _, _, _, _, e⟩
  · simpa [e] using h t
  · simp only [e, peersOf_setPeers]
    split
    · exact (h _).filter _
    · exact h t
  · simpa [e] using h t
  · simp only [e, peersOf_setPeers]
    split
    · rw [List.nodup_append]
      refine ⟨h _, by simp, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      subst hab hb
      exact h4 ha
    · exact h t
  · simpa [e] using h t

/-- A GRAFT from an explicit peer, or in a backoff for a joined topic, is answered with a PRUNE. -/
private theorem graft_prune
    (h : src ∈ s.explicit ∨ (g.topicId ∈ s.topics ∧ now < backoffEnd s.backoff g.topicId src)) :
    ∃ b, (src, pruneOf g.topicId b) ∈
      (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).2.control := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _, _, _, e⟩ | ⟨h1, _, h3, _, _, _⟩
  · exact ⟨0, by simp [e]⟩
  · exact ⟨remainingSeconds now (backoffEnd s.backoff g.topicId src + backoffMs), by simp [e]⟩
  · rcases h with h | ⟨h3, h4⟩
    · exact absurd h h1
    · rcases h2 with h2 | h2
      · exact absurd h3 h2
      · exact absurd h4 h2.1
  · rcases h with h | ⟨_, h⟩
    · exact absurd h h1
    · exact absurd h h3
  · rcases h with h | ⟨_, h⟩
    · exact absurd h h1
    · exact absurd h h3

/-- A GRAFT for another topic keeps the mesh of a topic and the backoff of its sender there. -/
private theorem graft_other {t : String} (ht : g.topicId ≠ t) :
    peersOf (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.mesh t =
        peersOf s.mesh t ∧
      backoffEnd (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.backoff t
        src = backoffEnd s.backoff t src := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;>
    simp [e, peersOf_setPeers, backoffEnd_setBackoff, extendBackoff, Ne.symm ht]

/-- A GRAFT for a joined topic that the score or the outbound quota declines gets a PRUNE.

The GRAFT leaves the mesh as it is, and names no event. -/
private theorem receiveGraft_declined
    -- The score of the sender is negative, or the mesh is at `D_hi` or above and it is inbound.
    (hd : negative = true ∨ (p.D_high ≤ (peersOf s.mesh g.topicId).length ∧ src ∉ s.outbound))
    -- The sender is not explicit.
    (hx : src ∉ s.explicit)
    -- The topic is joined.
    (ht : g.topicId ∈ s.topics)
    -- The backoff of the sender for the topic ends at or before now.
    (hb : backoffEnd s.backoff g.topicId src ≤ now)
    -- The sender is not in the mesh of the topic.
    (hm : src ∉ peersOf s.mesh g.topicId) :
    -- The PRUNE carries the pruning backoff, and the backoff ends at now plus it or later.
    receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g =
      ({ s with
          backoff := extendBackoff s.backoff g.topicId src (now + pruneBackoffS.toNat * 1000) },
        { out with control := out.control ++ [(src, pruneOf g.topicId pruneBackoffS)] }) := by
  have hb' : ¬ now < backoffEnd s.backoff g.topicId src := Nat.not_lt.2 hb
  simp [receiveGraft, hx, ht, hb', hm, hd]

end Graft

section Message

variable (p : GossipsubParameters) (c : ClientChoices) (msgId : Message → MessageId)
  (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (s : RouterState)
  (out : RouterOutput) (m : Message)

/-- A message changes only the caches, and adds only an accepted, new message to the outputs. -/
private theorem message_step :
    -- The state changes only in its seen cache and its message cache.
    (∃ se mc, (receiveMessage p c msgId validate now src (s, out) m).1 =
      { s with seen := se, mcache := mc } ∧
      -- The new seen cache holds, within its lifetime, every ID that the old one held.
      ∀ id, s.seen.contains now (p.seen_ttl * 1000) id = true →
        se.contains now (p.seen_ttl * 1000) id = true) ∧
    -- A new forward carries `m`, on a joined topic, with an ID not in the seen cache, and accepted.
    (∀ x ∈ (receiveMessage p c msgId validate now src (s, out) m).2.forward,
      x ∈ out.forward ∨ (x.2 = m ∧ m.topic ∈ s.topics ∧
        s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false ∧ validate m = .accept)) ∧
    -- A new delivery is `m`, on a joined topic, with an ID not in the seen cache, and accepted.
    (∀ y ∈ (receiveMessage p c msgId validate now src (s, out) m).2.delivered,
      y ∈ out.delivered ∨ (y = m ∧ m.topic ∈ s.topics ∧
        s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false ∧ validate m = .accept)) ∧
    -- The control messages stay.
    (receiveMessage p c msgId validate now src (s, out) m).2.control = out.control ∧
    -- The answers stay.
    (receiveMessage p c msgId validate now src (s, out) m).2.answers = out.answers := by
  unfold receiveMessage
  by_cases hs : m.topic ∉ s.topics ∨ s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true
  · simp only [hs, ↓reduceIte]
    exact ⟨⟨s.seen, s.mcache, rfl, fun _ h => h⟩, fun x hx => Or.inl hx, fun x hx => Or.inl hx,
      trivial, trivial⟩
  · have ht : m.topic ∈ s.topics := Classical.byContradiction fun h => hs (Or.inl h)
    have hc : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false := by
      cases hh : s.seen.contains now (p.seen_ttl * 1000) (msgId m)
      · rfl
      · exact absurd (Or.inr hh) hs
    simp only [hs, ↓reduceIte]
    have mono : ∀ id, s.seen.contains now (p.seen_ttl * 1000) id = true →
        (s.seen.insert now (msgId m)).contains now (p.seen_ttl * 1000) id = true :=
      fun id h => Cache.contains_insert_mono _ _ _ _ _ _ h
    cases hv : validate m with
    | accept =>
      refine ⟨⟨_, _, rfl, mono⟩, ?_, ?_, rfl, rfl⟩
      · intro x hx
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨a, _, rfl⟩
        · exact Or.inl hx
        · exact Or.inr ⟨rfl, ht, hc, rfl⟩
      · intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact Or.inl hy
        · exact Or.inr ⟨hy, ht, hc, rfl⟩
    | ignore r =>
      exact ⟨⟨_, s.mcache, rfl, mono⟩, fun x hx => Or.inl hx, fun x hx => Or.inl hx, rfl, rfl⟩
    | reject r =>
      exact ⟨⟨_, s.mcache, rfl, mono⟩, fun x hx => Or.inl hx, fun x hx => Or.inl hx, rfl, rfl⟩

/-- Receiving a message keeps the seen IDs, and records the ID of what it forwards or delivers. -/
private theorem message_step_seen :
    -- The seen cache keeps every ID it holds, each at its time or later.
    (∀ id t, s.seen.Holds id t →
      (receiveMessage p c msgId validate now src (s, out) m).1.seen.Holds id t) ∧
    -- A new forward carries `m`, whose ID the seen cache then holds at the current time or later.
    (∀ x ∈ (receiveMessage p c msgId validate now src (s, out) m).2.forward, x ∈ out.forward ∨
      (x.2 = m ∧
        (receiveMessage p c msgId validate now src (s, out) m).1.seen.Holds (msgId m) now)) ∧
    -- A new delivery is `m`, whose ID the seen cache then holds at the current time or later.
    (∀ y ∈ (receiveMessage p c msgId validate now src (s, out) m).2.delivered, y ∈ out.delivered ∨
      (y = m ∧ (receiveMessage p c msgId validate now src (s, out) m).1.seen.Holds (msgId m) now))
    := by
  unfold receiveMessage
  by_cases hs : m.topic ∉ s.topics ∨ s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true
  · simp only [hs, ↓reduceIte]
    exact ⟨fun _ _ h => h, fun x hx => Or.inl hx, fun y hy => Or.inl hy⟩
  · simp only [hs, ↓reduceIte]
    have mono := fun id t (h : s.seen.Holds id t) =>
      Cache.holds_insert_mono s.seen now (msgId m) id h
    cases hv : validate m with
    | accept =>
      refine ⟨mono, fun x hx => ?_, fun y hy => ?_⟩
      · simp only [List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨a, _, rfl⟩
        · exact Or.inl hx
        · exact Or.inr ⟨rfl, Cache.holds_insert _ _ _⟩
      · simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact Or.inl hy
        · exact Or.inr ⟨rfl, Cache.holds_insert _ _ _⟩
    | ignore r => exact ⟨mono, fun x hx => Or.inl hx, fun y hy => Or.inl hy⟩
    | reject r => exact ⟨mono, fun x hx => Or.inl hx, fun y hy => Or.inl hy⟩

/-- A message adds nothing to the forwards and deliveries, or it was not seen and adds itself. -/
private theorem message_step_out :
    -- First case: the forwards stay.
    ((receiveMessage p c msgId validate now src (s, out) m).2.forward = out.forward ∧
      -- The deliveries stay.
      (receiveMessage p c msgId validate now src (s, out) m).2.delivered = out.delivered) ∨
    -- Second case: the ID of `m` was not in the seen cache.
    (s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false ∧
      -- `m` goes to its mesh and explicit peers that want it whole, except its sender.
      (receiveMessage p c msgId validate now src (s, out) m).2.forward =
        out.forward ++
          ((peersOf s.mesh m.topic ++ s.explicit).filter fun q =>
            q != src && relaysTo p now s (msgId m) q && !getsPartial c s q m.topic).map (·, m) ∧
      -- `m` joins the deliveries.
      (receiveMessage p c msgId validate now src (s, out) m).2.delivered =
        out.delivered ++ [m]) := by
  unfold receiveMessage
  by_cases hs : m.topic ∉ s.topics ∨ s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true
  · exact Or.inl ⟨by simp only [hs, ↓reduceIte], by simp only [hs, ↓reduceIte]⟩
  · have hc : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false := by
      cases hh : s.seen.contains now (p.seen_ttl * 1000) (msgId m)
      · rfl
      · exact absurd (Or.inr hh) hs
    simp only [hs, ↓reduceIte]
    cases validate m with
    | accept => exact Or.inr ⟨hc, rfl, rfl⟩
    | ignore r => exact Or.inl ⟨rfl, rfl⟩
    | reject r => exact Or.inl ⟨rfl, rfl⟩

/-- A message adds nothing to the deliveries and partial forwards, or adds itself to both. -/
private theorem message_step_partial :
    -- First case: the deliveries stay.
    ((receiveMessage p c msgId validate now src (s, out) m).2.delivered = out.delivered ∧
      -- The peers listed for partial messages stay.
      (receiveMessage p c msgId validate now src (s, out) m).2.partialForward =
        out.partialForward) ∨
    -- Second case: `m` joins the deliveries.
    ((receiveMessage p c msgId validate now src (s, out) m).2.delivered = out.delivered ++ [m] ∧
      -- Its mesh and explicit peers that want it and get partials, except the sender, are listed.
      (receiveMessage p c msgId validate now src (s, out) m).2.partialForward =
        out.partialForward ++
          ((peersOf s.mesh m.topic ++ s.explicit).filter fun q =>
            q != src && relaysTo p now s (msgId m) q && getsPartial c s q m.topic).map
            (·, m.topic)) := by
  unfold receiveMessage
  by_cases hs : m.topic ∉ s.topics ∨ s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true
  · exact Or.inl ⟨by simp only [hs, ↓reduceIte], by simp only [hs, ↓reduceIte]⟩
  · simp only [hs, ↓reduceIte]
    cases validate m with
    | accept => exact Or.inr ⟨rfl, rfl⟩
    | ignore r => exact Or.inl ⟨rfl, rfl⟩
    | reject r => exact Or.inl ⟨rfl, rfl⟩

end Message

section Prune

/-- A PRUNE only removes a peer from a mesh, and leaves the topics, peers and caches. -/
private theorem prune_step (pruneBackoffMs now : Nat) (src : PeerId) (s : RouterState)
    (e : List (PeerId × ScoreEvent)) (q : Prune) :
    -- The topics stay.
    (receivePrune pruneBackoffMs now src (s, e) q).1.topics = s.topics ∧
    -- The explicit peers stay.
    (receivePrune pruneBackoffMs now src (s, e) q).1.explicit = s.explicit ∧
    -- The message cache and the seen cache stay.
    (receivePrune pruneBackoffMs now src (s, e) q).1.mcache = s.mcache ∧
    (receivePrune pruneBackoffMs now src (s, e) q).1.seen = s.seen ∧
    -- The fanout stays.
    (receivePrune pruneBackoffMs now src (s, e) q).1.fanout = s.fanout ∧
    -- The topics of the peers stay.
    (receivePrune pruneBackoffMs now src (s, e) q).1.peerTopics = s.peerTopics ∧
    -- Each mesh holds only peers that it held before.
    ∀ t x, x ∈ peersOf (receivePrune pruneBackoffMs now src (s, e) q).1.mesh t →
      x ∈ peersOf s.mesh t := by
  by_cases ht : q.topicId ∈ s.topics
  · refine ⟨by simp [receivePrune, ht], by simp [receivePrune, ht], by simp [receivePrune, ht],
      by simp [receivePrune, ht], by simp [receivePrune, ht], by simp [receivePrune, ht],
      fun t x hx => ?_⟩
    simp only [receivePrune, ht, not_true_eq_false, ↓reduceIte, peersOf_setPeers] at hx
    by_cases h : t = q.topicId
    · simp only [h, ↓reduceIte, List.mem_filter] at hx
      rw [h]; exact hx.1
    · simpa [h] using hx
  · have e' : (receivePrune pruneBackoffMs now src (s, e) q).1 = s := by
      simp [receivePrune, ht]
    rw [e']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun t x hx => hx⟩

/-- A PRUNE keeps each mesh free of a repeated peer.

It needs no mesh to hold a peer twice before the PRUNE. -/
private theorem prune_step_nodup (pruneBackoffMs now : Nat) (src : PeerId) (s : RouterState)
    (e : List (PeerId × ScoreEvent)) (q : Prune) (h : ∀ t, (peersOf s.mesh t).Nodup) (t : String) :
    (peersOf (receivePrune pruneBackoffMs now src (s, e) q).1.mesh t).Nodup := by
  by_cases ht : q.topicId ∈ s.topics
  · simp only [receivePrune, ht, not_true_eq_false, ↓reduceIte, peersOf_setPeers]
    split
    · exact (h _).filter _
    · exact h t
  · simpa [receivePrune, ht] using h t

end Prune

section Folds

variable (p : GossipsubParameters) (c : ClientChoices) (pruneBackoffS : UInt64)
  (backoffMs pruneBackoffMs now : Nat) (src : PeerId) (negative : Bool)

/-- The fold of the messages starts from any state, and sends no control message. -/
private theorem message_fold
    -- The message ID and the validation.
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    -- The state before the fold, and the messages.
    (s0 : RouterState) (l : List Message) :
    -- The state changes only in its seen cache and its message cache.
    (∃ se mc, (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).1 =
      { s0 with seen := se, mcache := mc } ∧
      -- The new seen cache holds, within its lifetime, every ID that the old one held.
      ∀ id, s0.seen.contains now (p.seen_ttl * 1000) id = true →
        se.contains now (p.seen_ttl * 1000) id = true) ∧
    -- A forward carries a message of the list, on a joined topic, with an unseen ID, and accepted.
    (∀ x ∈ (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.forward,
      x.2 ∈ l ∧ x.2.topic ∈ s0.topics ∧
        s0.seen.contains now (p.seen_ttl * 1000) (msgId x.2) = false ∧ validate x.2 = .accept) ∧
    -- A delivery is a message of the list, on a joined topic, with an unseen ID, and accepted.
    (∀ y ∈ (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.delivered,
      y ∈ l ∧ y.topic ∈ s0.topics ∧
        s0.seen.contains now (p.seen_ttl * 1000) (msgId y) = false ∧ validate y = .accept) ∧
    -- No control message is sent.
    (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.control = [] ∧
    -- No answer is sent.
    (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.answers = [] := by
  have H := foldl_inv l (fun a : RouterState × RouterOutput =>
    (∃ se mc, a.1 = { s0 with seen := se, mcache := mc } ∧
      ∀ id, s0.seen.contains now (p.seen_ttl * 1000) id = true →
        se.contains now (p.seen_ttl * 1000) id = true) ∧
    (∀ x ∈ a.2.forward, x.2 ∈ l ∧ x.2.topic ∈ s0.topics ∧
      s0.seen.contains now (p.seen_ttl * 1000) (msgId x.2) = false ∧ validate x.2 = .accept) ∧
    (∀ y ∈ a.2.delivered, y ∈ l ∧ y.topic ∈ s0.topics ∧
      s0.seen.contains now (p.seen_ttl * 1000) (msgId y) = false ∧ validate y = .accept) ∧
    a.2.control = [] ∧ a.2.answers = []) (receiveMessage p c msgId validate now src) ?_
    (b := (s0, {})) ⟨⟨s0.seen, s0.mcache, rfl, fun _ h => h⟩, by simp, by simp, rfl, rfl⟩
  · exact H
  rintro ⟨s, o⟩ m hm ⟨⟨se, mc, hs, hmono⟩, hf, hd, hc, ha⟩
  simp only at hs hf hd hc ha
  subst hs
  obtain ⟨⟨se', mc', hs', hmono'⟩, hf', hd', hc', ha'⟩ :=
    message_step p c msgId validate now src { s0 with seen := se, mcache := mc } o m
  refine ⟨⟨se', mc', ?_, fun id h => hmono' id (hmono id h)⟩, ?_, ?_, ?_, ?_⟩
  · rw [hs']
  · intro x hx
    rcases hf' x hx with h | ⟨h1, h2, h3, h4⟩
    · exact hf x h
    · rw [h1]
      refine ⟨hm, h2, ?_, h4⟩
      cases hh : s0.seen.contains now (p.seen_ttl * 1000) (msgId m)
      · rfl
      · have := hmono' _ (hmono _ hh)
        simp_all
  · intro y hy
    rcases hd' y hy with h | ⟨h1, h2, h3, h4⟩
    · exact hd y h
    · rw [h1]
      refine ⟨hm, h2, ?_, h4⟩
      cases hh : s0.seen.contains now (p.seen_ttl * 1000) (msgId m)
      · rfl
      · have := hmono' _ (hmono _ hh)
        simp_all
  · rw [hc', hc]
  · rw [ha', ha]

/-- Each peer that the messages list for partial messages is not the sender, and gets them. -/
private theorem message_partialForward (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (s0 : RouterState) (l : List Message) :
    ∀ x ∈ (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.partialForward,
      x.1 ≠ src ∧ getsPartial c s0 x.1 x.2 = true := by
  have H := foldl_inv l (fun a : RouterState × RouterOutput =>
    (∃ se mc, a.1 = { s0 with seen := se, mcache := mc }) ∧
    ∀ x ∈ a.2.partialForward, x.1 ≠ src ∧ getsPartial c s0 x.1 x.2 = true)
    (receiveMessage p c msgId validate now src) ?_ (b := (s0, {}))
    ⟨⟨s0.seen, s0.mcache, rfl⟩, by simp⟩
  · exact H.2
  rintro ⟨s, o⟩ m _ ⟨⟨se, mc, hs⟩, hf⟩
  simp only at hs hf
  subst hs
  obtain ⟨⟨se', mc', hs', -⟩, -⟩ :=
    message_step p c msgId validate now src { s0 with seen := se, mcache := mc } o m
  refine ⟨⟨se', mc', by rw [hs']⟩, fun x hx => ?_⟩
  unfold receiveMessage at hx
  dsimp only at hx
  split at hx
  · exact hf x hx
  · split at hx
    · simp only [List.mem_append, List.mem_map, List.mem_filter] at hx
      rcases hx with hx | ⟨q, ⟨-, hq⟩, rfl⟩
      · exact hf x hx
      · simp only [Bool.and_eq_true, bne_iff_ne] at hq
        exact ⟨hq.1.1, hq.2⟩
    · exact hf x hx

/-- The messages list, after each delivery, its mesh and explicit peers that want partials. -/
private theorem message_fold_partialForward (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (s0 : RouterState) (l : List Message) :
    (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.partialForward =
      List.flatMap (fun m => ((peersOf s0.mesh m.topic ++ s0.explicit).filter fun q =>
        q != src && relaysTo p now s0 (msgId m) q && getsPartial c s0 q m.topic).map (·, m.topic))
        (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.delivered := by
  have H := foldl_inv l (fun a : RouterState × RouterOutput =>
    a.1.mesh = s0.mesh ∧ a.1.explicit = s0.explicit ∧ a.1.dontSend = s0.dontSend ∧
    getsPartial c a.1 = getsPartial c s0 ∧
    a.2.partialForward =
      List.flatMap (fun m => ((peersOf s0.mesh m.topic ++ s0.explicit).filter fun q =>
        q != src && relaysTo p now s0 (msgId m) q && getsPartial c s0 q m.topic).map (·, m.topic))
        a.2.delivered)
    (receiveMessage p c msgId validate now src) ?_ (b := (s0, {})) ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact H.2.2.2.2
  rintro ⟨s, o⟩ m _ ⟨hm, hx, hd, hg, hf⟩
  simp only at hm hx hd hg hf
  obtain ⟨⟨se, mc, es, -⟩, -⟩ := message_step p c msgId validate now src s o m
  refine ⟨by rw [es]; exact hm, by rw [es]; exact hx, by rw [es]; exact hd, by rw [es]; exact hg,
    ?_⟩
  rcases message_step_partial p c msgId validate now src s o m with ⟨d, f⟩ | ⟨d, f⟩
  · rw [f, d]
    exact hf
  · have hr : relaysTo p now s = relaysTo p now s0 := by
      funext id q
      simp only [relaysTo, hd]
    rw [f, d, List.flatMap_append, ← hf, hm, hx, hr, hg]
    simp

/-- The fold of the GRAFTs: what it keeps, what it adds to the mesh, and how a backoff grows. -/
private theorem graft_fold (a1 : RouterState × RouterOutput) (l : List Graft) :
    -- The pair `a2` is the state and output after the GRAFTs `l` from the sender, from `a1`.
    let a2 := l.foldl (receiveGraft p pruneBackoffS backoffMs now src negative) a1
    -- The topics stay.
    a2.1.topics = a1.1.topics ∧
    -- The explicit and the outbound peers stay.
    a2.1.explicit = a1.1.explicit ∧
    a2.1.outbound = a1.1.outbound ∧
    -- The message cache stays.
    a2.1.mcache = a1.1.mcache ∧
    -- The forwards, the deliveries and the answers stay.
    a2.2.forward = a1.2.forward ∧
    a2.2.delivered = a1.2.delivered ∧
    a2.2.answers = a1.2.answers ∧
    -- Every control message already sent stays.
    (∀ x ∈ a1.2.control, x ∈ a2.2.control) ∧
    -- The seen cache stays.
    a2.1.seen = a1.1.seen ∧
    -- A new control message carries no IWANT.
    (∀ x ∈ a2.2.control, x ∈ a1.2.control ∨ x.2.iwant = []) ∧
    -- A peer of a mesh after the fold was there before, or it is the sender, under the facts below.
    (∀ t, ∀ x ∈ peersOf a2.1.mesh t, x ∈ peersOf a1.1.mesh t ∨
      -- The peer is the sender.
      (x = src ∧
        -- The topic is joined.
        t ∈ a1.1.topics ∧
        -- The sender is not explicit.
        src ∉ a1.1.explicit ∧
        -- The backoff of the sender for the topic ends at or before now.
        backoffEnd a1.1.backoff t src ≤ now ∧
        -- The score of the sender is not negative.
        negative = false ∧
        -- The mesh held fewer peers than the high bound, or the sender is outbound.
        ((peersOf a1.1.mesh t).length < p.D_high ∨ src ∈ a1.1.outbound) ∧
        -- A GRAFT of the list names the topic.
        ∃ g ∈ l, g.topicId = t)) := by
  intro a2
  have H := foldl_inv l (fun a : RouterState × RouterOutput =>
    a.1.topics = a1.1.topics ∧ a.1.explicit = a1.1.explicit ∧ a.1.outbound = a1.1.outbound ∧
    a.1.mcache = a1.1.mcache ∧ a.2.forward = a1.2.forward ∧ a.2.delivered = a1.2.delivered ∧
    a.2.answers = a1.2.answers ∧ (∀ x ∈ a1.2.control, x ∈ a.2.control) ∧
    a.1.seen = a1.1.seen ∧
    (∀ x ∈ a.2.control, x ∈ a1.2.control ∨ x.2.iwant = []) ∧
    (∀ t, ∀ x ∈ peersOf a.1.mesh t, x ∈ peersOf a1.1.mesh t ∨
      (x = src ∧ t ∈ a1.1.topics ∧ src ∉ a1.1.explicit ∧ backoffEnd a1.1.backoff t src ≤ now ∧
        negative = false ∧ ((peersOf a1.1.mesh t).length < p.D_high ∨ src ∈ a1.1.outbound) ∧
        ∃ g ∈ l, g.topicId = t)) ∧
    -- A backoff of the sender that has ended had ended before the fold, since none shortens.
    (∀ t, backoffEnd a.1.backoff t src ≤ now → backoffEnd a1.1.backoff t src ≤ now) ∧
    (∀ t, backoffEnd a.1.backoff t src ≤ now →
      (peersOf a1.1.mesh t).Sublist (peersOf a.1.mesh t)))
    (receiveGraft p pruneBackoffS backoffMs now src negative) ?_
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => hx, rfl, fun x hx => Or.inl hx,
      fun t x hx => Or.inl hx, fun t h => h, fun t _ => List.Sublist.refl _⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩ := H
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  rintro ⟨s, o⟩ g hg ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ :=
    graft_fields p pruneBackoffS backoffMs now src negative s o g
  have S2 := graft_step_sublist p pruneBackoffS backoffMs now src negative s o g
  have S3 := graft_step_mesh p pruneBackoffS backoffMs now src negative s o g
  have bm := graft_backoff_mono p pruneBackoffS backoffMs now src negative s o g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f1, h1]
  · rw [f2, h2]
  · rw [f3, h3]
  · rw [f4, h4]
  · rw [f5, h5]
  · rw [f6, h6]
  · rw [f7, h7]
  · exact fun x hx => graft_control_mono p pruneBackoffS backoffMs now src negative s o g (h8 x hx)
  · rw [f8, h9]
  · intro x hx
    rcases graft_control_iwant p pruneBackoffS backoffMs now src negative s o g hx with h | h
    · exact h10 x h
    · exact Or.inr h
  · intro t x hx
    rcases S3 t x hx with h | ⟨k1, k2, k3, k4, k5, kn, k6⟩
    · exact h11 t x h
    · subst k2
      have hl := (h13 g.topicId k5).length_le
      refine Or.inr ⟨k1, ?_, ?_, h12 g.topicId k5, kn, ?_, g, hg, rfl⟩
      · rw [← h1]; exact k3
      · rw [← h2]; exact k4
      · rcases k6 with k6 | k6
        · exact Or.inl (by omega)
        · exact Or.inr (by rw [← h3]; exact k6)
  · intro t ht
    exact h12 t (Nat.le_trans (bm t) ht)
  · intro t ht
    exact (h13 t (Nat.le_trans (bm t) ht)).trans (S2 t ht)

/-- The fold of the GRAFTs never shortens the backoff of their sender. -/
private theorem graft_fold_backoff_mono (t : String) (l : List Graft)
    (acc : RouterState × RouterOutput) :
    backoffEnd acc.1.backoff t src ≤
      backoffEnd (l.foldl (receiveGraft p pruneBackoffS backoffMs now src negative) acc).1.backoff
        t src :=
  foldl_inv l (fun a : RouterState × RouterOutput =>
      backoffEnd acc.1.backoff t src ≤ backoffEnd a.1.backoff t src) _
    (fun ⟨s, o⟩ g _ h =>
      Nat.le_trans h (graft_backoff_mono p pruneBackoffS backoffMs now src negative s o g t))
    (Nat.le_refl _)

/-- The first GRAFT of a topic that the score or the quota declines gets a PRUNE with a backoff. -/
private theorem graft_fold_declined {t : String} (l : List Graft)
    -- A GRAFT of the list names the topic.
    (hg : ∃ g ∈ l, g.topicId = t)
    -- `acc` is the state and the output before the fold.
    (acc : RouterState × RouterOutput)
    -- The score of the sender is negative, or the mesh is at `D_hi` or above and it is inbound.
    (hd : negative = true ∨ (p.D_high ≤ (peersOf acc.1.mesh t).length ∧ src ∉ acc.1.outbound))
    -- The sender is not explicit.
    (hx : src ∉ acc.1.explicit)
    -- The topic is joined.
    (ht : t ∈ acc.1.topics)
    -- The backoff of the sender for the topic ends at or before now.
    (hb : backoffEnd acc.1.backoff t src ≤ now)
    -- The sender is not in the mesh of the topic.
    (hm : src ∉ peersOf acc.1.mesh t) :
    -- The PRUNE carries the pruning backoff, and the backoff ends at now plus it or later.
    (src, pruneOf t pruneBackoffS) ∈
        (l.foldl (receiveGraft p pruneBackoffS backoffMs now src negative) acc).2.control ∧
      -- After the fold, its backoff for the topic ends at now plus the pruning backoff or later.
      now + pruneBackoffS.toNat * 1000 ≤
        backoffEnd (l.foldl (receiveGraft p pruneBackoffS backoffMs now src negative) acc).1.backoff
          t src := by
  induction l generalizing acc with
  | nil =>
    obtain ⟨g, hg, -⟩ := hg
    simp at hg
  | cons g l ih =>
    obtain ⟨s, o⟩ := acc
    simp only [List.foldl]
    by_cases hgt : g.topicId = t
    · subst hgt
      have e :=
        receiveGraft_declined p pruneBackoffS backoffMs now src negative s o g hd hx ht hb hm
      have G := graft_fold p pruneBackoffS backoffMs now src negative
        (receiveGraft p pruneBackoffS backoffMs now src negative (s, o) g) l
      refine ⟨G.2.2.2.2.2.2.2.1 _ (by rw [e]; simp), Nat.le_trans ?_
        (graft_fold_backoff_mono p pruneBackoffS backoffMs now src negative g.topicId l _)⟩
      rw [e]
      simp only [extendBackoff, backoffEnd_setBackoff, and_self, ↓reduceIte]
      exact Nat.le_max_right _ _
    · obtain ⟨f1, f2, f3, -⟩ := graft_fields p pruneBackoffS backoffMs now src negative s o g
      obtain ⟨o1, o2⟩ := graft_other p pruneBackoffS backoffMs now src negative s o g hgt
      refine ih ?_ _ (by rw [o1, f3]; exact hd) (by rw [f2]; exact hx) (by rw [f1]; exact ht)
        (by rw [o2]; exact hb) (by rw [o1]; exact hm)
      obtain ⟨g', hg', hgt'⟩ := hg
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact absurd hgt' hgt
      · exact ⟨g', hg', hgt'⟩

/-- A GRAFT of the list that is owed a PRUNE gets one, whatever the other GRAFTs do. -/
private theorem graft_fold_prune {g : Graft} (l : List Graft) (hg : g ∈ l)
    (acc : RouterState × RouterOutput)
    (h : src ∈ acc.1.explicit ∨
      (g.topicId ∈ acc.1.topics ∧ now < backoffEnd acc.1.backoff g.topicId src)) :
    ∃ b, (src, pruneOf g.topicId b) ∈
      (l.foldl (receiveGraft p pruneBackoffS backoffMs now src negative) acc).2.control := by
  induction l generalizing acc with
  | nil => simp at hg
  | cons x l ih =>
    obtain ⟨s, o⟩ := acc
    simp only [List.foldl]
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨b, hb⟩ := graft_prune p pruneBackoffS backoffMs now src negative s o g h
      have G := graft_fold p pruneBackoffS backoffMs now src negative
        (receiveGraft p pruneBackoffS backoffMs now src negative (s, o) g) l
      exact ⟨b, G.2.2.2.2.2.2.2.1 _ hb⟩
    · apply ih hg
      obtain ⟨f1, f2, -⟩ := graft_fields p pruneBackoffS backoffMs now src negative s o x
      rw [f1, f2]
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, Nat.lt_of_lt_of_le h2
          (graft_backoff_mono p pruneBackoffS backoffMs now src negative s o x _)⟩

/-- The fold of the messages keeps the seen IDs, records those it sends, and forwards deliveries. -/
private theorem message_fold_seen
    -- The message ID and the validation.
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    -- The state before the fold, and the messages.
    (s0 : RouterState) (l : List Message) :
    -- The seen cache keeps every ID it holds, each at its time or later.
    (∀ id t, s0.seen.Holds id t →
      (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).1.seen.Holds id t) ∧
    -- The seen cache then holds the ID of each forward, at the time of the RPC or later.
    (∀ x ∈ (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.forward,
      (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).1.seen.Holds
        (msgId x.2) now) ∧
    -- The seen cache then holds the ID of each delivery, at the time of the RPC or later.
    (∀ y ∈ (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.delivered,
      (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).1.seen.Holds (msgId y) now) ∧
    -- Each delivery goes to its mesh and explicit peers that want it whole, except the sender.
    (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.forward =
      List.flatMap (fun m => ((peersOf s0.mesh m.topic ++ s0.explicit).filter fun q =>
        q != src && relaysTo p now s0 (msgId m) q && !getsPartial c s0 q m.topic).map (·, m))
        (l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.delivered ∧
    -- With a positive lifetime of the seen cache, it delivers at most one message of each ID.
    (0 < p.seen_ttl →
      ((l.foldl (receiveMessage p c msgId validate now src) (s0, {})).2.delivered.map msgId).Nodup)
    := by
  have H := foldl_inv l (fun a : RouterState × RouterOutput =>
    (∀ id t, s0.seen.Holds id t → a.1.seen.Holds id t) ∧
    (∀ x ∈ a.2.forward, a.1.seen.Holds (msgId x.2) now) ∧
    (∀ y ∈ a.2.delivered, a.1.seen.Holds (msgId y) now) ∧
    a.1.mesh = s0.mesh ∧ a.1.explicit = s0.explicit ∧ a.1.dontSend = s0.dontSend ∧
    getsPartial c a.1 = getsPartial c s0 ∧
    a.2.forward =
      List.flatMap (fun m => ((peersOf s0.mesh m.topic ++ s0.explicit).filter fun q =>
        q != src && relaysTo p now s0 (msgId m) q && !getsPartial c s0 q m.topic).map (·, m))
        a.2.delivered ∧
    (0 < p.seen_ttl → (a.2.delivered.map msgId).Nodup))
    (receiveMessage p c msgId validate now src) ?_ (b := (s0, {}))
    ⟨fun _ _ h => h, by simp, by simp, rfl, rfl, rfl, rfl, rfl, by simp⟩
  · exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2⟩
  rintro ⟨s, o⟩ m _ ⟨h1, h2, h3, hm, hx, hd, hg, hf, hn⟩
  simp only at h3 hm hx hd hg hf hn
  obtain ⟨⟨se, mc, es, -⟩, -⟩ := message_step p c msgId validate now src s o m
  obtain ⟨k1, k2, k3⟩ := message_step_seen p c msgId validate now src s o m
  refine ⟨fun id t h => k1 id t (h1 id t h), fun x hx => ?_, fun y hy => ?_, by rw [es]; exact hm,
    by rw [es]; exact hx, by rw [es]; exact hd, by rw [es]; exact hg, ?_, fun hp => ?_⟩
  · rcases k2 x hx with h | ⟨rfl, h⟩
    · exact k1 _ _ (h2 x h)
    · exact h
  · rcases k3 y hy with h | ⟨rfl, h⟩
    · exact k1 _ _ (h3 y h)
    · exact h
  · rcases message_step_out p c msgId validate now src s o m with ⟨f, d⟩ | ⟨-, f, d⟩
    · rw [f, d]
      exact hf
    · have hr : relaysTo p now s = relaysTo p now s0 := by
        funext id q
        simp only [relaysTo, hd]
      rw [f, d, List.flatMap_append, ← hf, hm, hx, hr, hg]
      simp
  · rcases message_step_out p c msgId validate now src s o m with ⟨-, d⟩ | ⟨c, -, d⟩
    · rw [d]
      exact hn hp
    · rw [d, List.map_append, List.nodup_append]
      refine ⟨hn hp, by simp, ?_⟩
      intro a ha b hb hab
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      rw [List.mem_singleton] at hz
      rw [hz] at hab
      have hc : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true := by
        rw [← hab]
        exact Cache.contains_of_holds _ (h3 y hy) (by omega)
      exact Bool.noConfusion (hc.symm.trans c)

/-- A GRAFT for a joined topic within the backoff of its sender puts the sender out of the mesh.

The later GRAFTs of the fold keep it out, since none of them ends the backoff. -/
private theorem graft_fold_leave (t : String) (l : List Graft) (acc : RouterState × RouterOutput)
    (hb : now < backoffEnd acc.1.backoff t src) (hx : src ∉ acc.1.explicit)
    (ht : t ∈ acc.1.topics) (h : src ∉ peersOf acc.1.mesh t ∨ ∃ g ∈ l, g.topicId = t) :
    src ∉ peersOf
      (l.foldl (receiveGraft p pruneBackoffS backoffMs now src negative) acc).1.mesh t := by
  induction l generalizing acc with
  | nil =>
    rcases h with h | ⟨g, hg, -⟩
    · exact h
    · simp at hg
  | cons g l ih =>
    obtain ⟨s, o⟩ := acc
    simp only [List.foldl]
    obtain ⟨f1, f2, -⟩ := graft_fields p pruneBackoffS backoffMs now src negative s o g
    have bm := graft_backoff_mono p pruneBackoffS backoffMs now src negative s o g t
    apply ih _ (Nat.lt_of_lt_of_le hb bm) (by rw [f2]; exact hx) (by rw [f1]; exact ht)
    by_cases hg : g.topicId = t
    · left
      subst hg
      rcases graft_cases p pruneBackoffS backoffMs now src negative s o g with
        ⟨h1, -⟩ | ⟨-, -, -, e⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩
      · exact absurd h1 hx
      · rw [e]
        simp [peersOf_setPeers]
      · rcases h2 with h2 | h2
        · exact absurd ht h2
        · exact absurd hb h2.1
      · exact absurd hb h3
      · exact absurd hb h3
    · rcases h with h | ⟨g', hg', ht'⟩
      · left
        intro hm
        rcases graft_step_mesh p pruneBackoffS backoffMs now src negative s o g t src hm with
          h' | ⟨-, -, -, -, h', -⟩
        · exact h h'
        · simp only at hb
          omega
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · exact absurd ht' hg
        · exact Or.inr ⟨g', hg', ht'⟩

/-- The fold of the PRUNEs only removes mesh peers, and keeps the rest that matters. -/
private theorem prune_fold (s : RouterState) (e : List (PeerId × ScoreEvent)) (l : List Prune) :
    let r := (l.foldl (receivePrune pruneBackoffMs now src) (s, e)).1
    r.topics = s.topics ∧ r.explicit = s.explicit ∧ r.mcache = s.mcache ∧ r.seen = s.seen ∧
    ∀ t x, x ∈ peersOf r.mesh t → x ∈ peersOf s.mesh t := by
  intro r
  refine foldl_inv l (fun a : RouterState × List (PeerId × ScoreEvent) =>
    a.1.topics = s.topics ∧ a.1.explicit = s.explicit ∧ a.1.mcache = s.mcache ∧
      a.1.seen = s.seen ∧ ∀ t x, x ∈ peersOf a.1.mesh t → x ∈ peersOf s.mesh t)
    (receivePrune pruneBackoffMs now src) ?_ ⟨rfl, rfl, rfl, rfl, fun t x hx => hx⟩
  rintro ⟨r, e'⟩ q _ ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨p1, p2, p3, p4, -, -, p5⟩ := prune_step pruneBackoffMs now src r e' q
  exact ⟨p1.trans h1, p2.trans h2, p3.trans h3, p4.trans h4, fun t x hx => h5 t x (p5 t x hx)⟩

/-- The fold of the PRUNEs never shortens the backoff of their sender. -/
private theorem prune_fold_backoff_mono (s : RouterState) (e : List (PeerId × ScoreEvent))
    (l : List Prune) (t : String) :
    backoffEnd s.backoff t src ≤
      backoffEnd (l.foldl (receivePrune pruneBackoffMs now src) (s, e)).1.backoff t src :=
  foldl_inv l (fun a : RouterState × List (PeerId × ScoreEvent) =>
      backoffEnd s.backoff t src ≤ backoffEnd a.1.backoff t src) _
    (fun ⟨r, e'⟩ q _ h => by
      refine Nat.le_trans h ?_
      by_cases hq : q.topicId ∈ r.topics
      · simp only [receivePrune, hq, not_true_eq_false, ↓reduceIte, backoffEnd_setBackoff]
        split
        · rename_i hts
          rw [hts.1]
          exact Nat.le_max_left _ _
        · exact Nat.le_refl _
      · simp [receivePrune, hq])
    (Nat.le_refl _)

/-- One IHAVE changes only the control messages and the counts of IHAVEs and asked IDs. -/
private theorem ihave_step (c : ClientChoices) (s : RouterState) (k : GossipCounts)
    (o : RouterOutput)
    (h : IHave) :
    -- The pair `r` is the counts and output after the IHAVE `h` from the sender.
    let r := receiveIHave p c now src s (k, o) h
    -- The forwards, the deliveries and the answers stay.
    r.2.forward = o.forward ∧
    r.2.delivered = o.delivered ∧
    r.2.answers = o.answers ∧
    -- The counts of answers stay.
    r.1.answered = k.answered ∧
    -- For every other peer, the counts of IHAVEs and of asked IDs stay.
    (∀ q, q ≠ src → countOf r.1.ihaves q = countOf k.ihaves q ∧
      countOf r.1.requested q = countOf k.requested q) ∧
    -- The count of IHAVEs of the sender is at most the larger of its old count and the cap.
    countOf r.1.ihaves src ≤ max (countOf k.ihaves src) c.maxIHaveMessages ∧
    -- The count of asked IDs of the sender is at most the larger of its old count and the cap.
    countOf r.1.requested src ≤ max (countOf k.requested src) c.maxIHaveLength ∧
    -- The IHAVE adds control messages `new` after the old ones.
    ∃ new, r.2.control = o.control ++ new ∧
      -- The count of IHAVEs of the sender grows by at least the number of IWANTs in `new`.
      (new.flatMap (·.2.iwant)).length + countOf k.ihaves src ≤ countOf r.1.ihaves src ∧
      -- The count of asked IDs of the sender grows by the number of IDs that those IWANTs name.
      countOf r.1.requested src =
        countOf k.requested src + ((new.flatMap (·.2.iwant)).flatMap (·.messageIds)).length ∧
      -- Each message of `new` goes to the sender, and the IHAVE names a joined topic.
      ∀ x ∈ new, x.1 = src ∧ h.topicId ∈ s.topics ∧
        -- It is one IWANT, whose IDs the IHAVE names.
        ∃ ids, x.2 = { iwant := [{ messageIds := ids }] } ∧ ∀ b ∈ ids, b ∈ h.messageIds ∧
          -- Each ID has 20 bytes and was not in the seen cache.
          ∃ id, MessageId.ofBytes? b = some id ∧
            s.seen.contains now (p.seen_ttl * 1000) id = false := by
  intro r
  by_cases hc : c.maxIHaveMessages ≤ countOf k.ihaves src
  · have hr : r = (k, o) := by simp only [r, receiveIHave, hc, ↓reduceIte]
    rw [hr]
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, Nat.le_max_left _ _, Nat.le_max_left _ _,
      [], by simp, by simp, by simp, by simp⟩
  · -- The IHAVE counts for its sender, one more than before and still within the cap.
    have hi : countOf (setCount k.ihaves src (countOf k.ihaves src + 1)) src =
        countOf k.ihaves src + 1 := countOf_setCount_self _ _ _
    have hle : countOf k.ihaves src + 1 ≤ max (countOf k.ihaves src) c.maxIHaveMessages := by
      omega
    by_cases ht : h.topicId ∈ s.topics
    · generalize hw : (wantedIds s.seen now (p.seen_ttl * 1000) h.messageIds).take
        (c.maxIHaveLength - countOf k.requested src) = ids at *
      cases ids with
      | nil =>
        have hr : r =
            ({ k with ihaves := setCount k.ihaves src (countOf k.ihaves src + 1) }, o) := by
          simp only [r, receiveIHave, hc, ht, not_true_eq_false, ↓reduceIte, hw]
        rw [hr]
        refine ⟨rfl, rfl, rfl, rfl, fun q hq => ⟨countOf_setCount_ne _ _ hq, rfl⟩,
          by simpa [hi] using hle, Nat.le_max_left _ _, [], by simp, by simp [hi], by simp,
          by simp⟩
      | cons b bs =>
        have hr : r = ({ k with
            ihaves := setCount k.ihaves src (countOf k.ihaves src + 1)
            requested := setCount k.requested src (countOf k.requested src + (b :: bs).length) },
            { o with
              control := o.control ++ [(src, { iwant := [{ messageIds := b :: bs }] })] }) := by
          simp only [r, receiveIHave, hc, ht, not_true_eq_false, ↓reduceIte, hw]
        have hq : countOf (setCount k.requested src
            (countOf k.requested src + (b :: bs).length)) src =
            countOf k.requested src + (b :: bs).length := countOf_setCount_self _ _ _
        have hlen : (b :: bs).length ≤ c.maxIHaveLength - countOf k.requested src := by
          rw [← hw]; exact List.length_take_le _ _
        rw [hr]
        refine ⟨rfl, rfl, rfl, rfl, fun q hq' => ⟨countOf_setCount_ne _ _ hq',
          countOf_setCount_ne _ _ hq'⟩, by simpa [hi] using hle, by simp only [hq]; omega,
          [(src, { iwant := [{ messageIds := b :: bs }] })], rfl,
          by dsimp only; rw [hi]; simp; omega,
          by dsimp only; rw [hq]; simp, ?_⟩
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        refine ⟨rfl, ht, _, rfl, fun b' hb' => ?_⟩
        have hb'' : b' ∈ wantedIds s.seen now (p.seen_ttl * 1000) h.messageIds :=
          List.mem_of_mem_take (hw ▸ hb')
        simp only [wantedIds, List.mem_eraseDups, List.mem_filter] at hb''
        obtain ⟨hb1, hb2⟩ := hb''
        refine ⟨hb1, ?_⟩
        cases ho : MessageId.ofBytes? b' with
        | none => simp [ho] at hb2
        | some id =>
          refine ⟨id, rfl, ?_⟩
          simpa [ho] using hb2
    · have hr : r = ({ k with ihaves := setCount k.ihaves src (countOf k.ihaves src + 1) }, o) := by
        simp only [r, receiveIHave, hc, ht, not_false_eq_true, ↓reduceIte]
      rw [hr]
      refine ⟨rfl, rfl, rfl, rfl, fun q hq => ⟨countOf_setCount_ne _ _ hq, rfl⟩,
        by simpa [hi] using hle, Nat.le_max_left _ _, [], by simp, by simp [hi], by simp, by simp⟩

/-- The IHAVEs change no output but the control messages, drop none, and add only IWANTs. -/
private theorem ihave_fold (c : ClientChoices) (s : RouterState) (k0 : GossipCounts)
    (o0 : RouterOutput)
    (l : List IHave) :
    -- The pair `r` is the counts and output after the IHAVEs `l` from the sender.
    let r := l.foldl (receiveIHave p c now src s) (k0, o0)
    -- The forwards, the deliveries and the answers stay.
    r.2.forward = o0.forward ∧
    r.2.delivered = o0.delivered ∧
    r.2.answers = o0.answers ∧
    -- The counts of answers stay.
    r.1.answered = k0.answered ∧
    -- For every other peer, the counts of IHAVEs and of asked IDs stay.
    (∀ q, q ≠ src → countOf r.1.ihaves q = countOf k0.ihaves q ∧
      countOf r.1.requested q = countOf k0.requested q) ∧
    -- The count of IHAVEs of the sender is at most the larger of its old count and the cap.
    countOf r.1.ihaves src ≤ max (countOf k0.ihaves src) c.maxIHaveMessages ∧
    -- The count of asked IDs of the sender is at most the larger of its old count and the cap.
    countOf r.1.requested src ≤ max (countOf k0.requested src) c.maxIHaveLength ∧
    -- The IHAVEs add control messages `new` after the old ones.
    ∃ new, r.2.control = o0.control ++ new ∧
      -- The count of IHAVEs of the sender grows by at least the number of IWANTs in `new`.
      (new.flatMap (·.2.iwant)).length + countOf k0.ihaves src ≤ countOf r.1.ihaves src ∧
      -- The count of asked IDs of the sender grows by the number of IDs that those IWANTs name.
      countOf r.1.requested src =
        countOf k0.requested src + ((new.flatMap (·.2.iwant)).flatMap (·.messageIds)).length ∧
      -- Each message of `new` goes to the sender, for an IHAVE of the list on a joined topic.
      ∀ x ∈ new, x.1 = src ∧ ∃ i ∈ l, i.topicId ∈ s.topics ∧
        -- It is one IWANT, whose IDs that IHAVE names.
        ∃ ids, x.2 = { iwant := [{ messageIds := ids }] } ∧ ∀ b ∈ ids, b ∈ i.messageIds ∧
          -- Each ID has 20 bytes and was not in the seen cache.
          ∃ id, MessageId.ofBytes? b = some id ∧
            s.seen.contains now (p.seen_ttl * 1000) id = false := by
  intro r
  refine foldl_inv l (fun r : GossipCounts × RouterOutput =>
    r.2.forward = o0.forward ∧ r.2.delivered = o0.delivered ∧ r.2.answers = o0.answers ∧
    r.1.answered = k0.answered ∧
    (∀ q, q ≠ src → countOf r.1.ihaves q = countOf k0.ihaves q ∧
      countOf r.1.requested q = countOf k0.requested q) ∧
    countOf r.1.ihaves src ≤ max (countOf k0.ihaves src) c.maxIHaveMessages ∧
    countOf r.1.requested src ≤ max (countOf k0.requested src) c.maxIHaveLength ∧
    ∃ new, r.2.control = o0.control ++ new ∧
      (new.flatMap (·.2.iwant)).length + countOf k0.ihaves src ≤ countOf r.1.ihaves src ∧
      countOf r.1.requested src =
        countOf k0.requested src + ((new.flatMap (·.2.iwant)).flatMap (·.messageIds)).length ∧
      ∀ x ∈ new, x.1 = src ∧ ∃ i ∈ l, i.topicId ∈ s.topics ∧
        ∃ ids, x.2 = { iwant := [{ messageIds := ids }] } ∧ ∀ b ∈ ids, b ∈ i.messageIds ∧
          ∃ id, MessageId.ofBytes? b = some id ∧
            s.seen.contains now (p.seen_ttl * 1000) id = false)
    (receiveIHave p c now src s) ?_ ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩,
      Nat.le_max_left _ _, Nat.le_max_left _ _, [], by simp, by simp, by simp, by simp⟩
  rintro ⟨k, o⟩ h hh ⟨h1, h2, h3, h4, h5, h6, h7, new, h8, h9, h10, h11⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, new', f1, f2, f3, f4⟩ := ihave_step p now src c s k o h
  refine ⟨e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, fun q hq => ⟨(e5 q hq).1.trans
    (h5 q hq).1, (e5 q hq).2.trans (h5 q hq).2⟩, by omega, by omega, new ++ new', by
    rw [f1, h8, List.append_assoc], by simp only [List.flatMap_append, List.length_append]; omega,
    by simp only [List.flatMap_append, List.length_append]; omega, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact h11 x hx
  · obtain ⟨x1, x2, x3⟩ := f4 x hx
    exact ⟨x1, h, hh, x2, x3⟩

/-- One ID of an IWANT changes only the answers and the count of that ID for the sender. -/
private theorem answer_step (c : ClientChoices) (s : RouterState) (k : GossipCounts)
    (o : RouterOutput)
    (id : MessageId) :
    -- The pair `r` is the counts and output after the answer to the ID `id` for the sender.
    let r := answerId c src s (k, o) id
    -- The forwards, the deliveries and the control messages stay.
    r.2.forward = o.forward ∧
    r.2.delivered = o.delivered ∧
    r.2.control = o.control ∧
    -- The counts of IHAVEs and of asked IDs stay.
    r.1.ihaves = k.ihaves ∧
    r.1.requested = k.requested ∧
    -- The count of answers of every other pair of a peer and an ID stays.
    (∀ e, e ≠ (src, id) → countOf r.1.answered e = countOf k.answered e) ∧
    -- The count of the sender for the ID is at most the larger of its old count and the limit.
    countOf r.1.answered (src, id) ≤ max (countOf k.answered (src, id)) c.gossipRetransmission ∧
    -- The ID adds answers to the sender, the messages `l`, after the old answers.
    ∃ l : List Message, r.2.answers = o.answers ++ l.map (src, ·) ∧
      -- Each message of `l` is the one that the cache holds under the ID.
      (∀ m ∈ l, s.mcache.get id = some m) ∧
      -- The count of the sender for the ID grows by the length of `l`.
      countOf r.1.answered (src, id) = countOf k.answered (src, id) + l.length := by
  intro r
  cases hg : s.mcache.get id with
  | none =>
    have hr : r = (k, o) := by simp only [r, answerId, hg]
    rw [hr]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Nat.le_max_left _ _, [], by simp, by simp,
      by simp⟩
  | some m =>
    by_cases hc : c.gossipRetransmission ≤ countOf k.answered (src, id)
    · have hr : r = (k, o) := by simp only [r, answerId, hg, hc, ↓reduceIte]
      rw [hr]
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Nat.le_max_left _ _, [], by simp, by simp,
        by simp⟩
    · have hr : r = ({ k with
            answered := setCount k.answered (src, id) (countOf k.answered (src, id) + 1) },
          { o with answers := o.answers ++ [(src, m)] }) := by
        simp only [r, answerId, hg, hc, ↓reduceIte]
      have ha : countOf (setCount k.answered (src, id) (countOf k.answered (src, id) + 1))
          (src, id) = countOf k.answered (src, id) + 1 := countOf_setCount_self _ _ _
      rw [hr]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun e he => countOf_setCount_ne _ _ he,
        by simp only [ha]; omega, [m], rfl, by simp, by simp [ha]⟩

/-- The IWANTs change no output but the answers, and no count but those of their sender. -/
private theorem iwant_fold (c : ClientChoices) (s : RouterState) (k0 : GossipCounts)
    (o0 : RouterOutput)
    (l : List IWant) :
    -- The pair `r` is the counts and output after the IWANTs `l` from the sender.
    let r := l.foldl (receiveIWant c src s) (k0, o0)
    -- The forwards, the deliveries and the control messages stay.
    r.2.forward = o0.forward ∧
    r.2.delivered = o0.delivered ∧
    r.2.control = o0.control ∧
    -- The counts of IHAVEs and of asked IDs stay.
    r.1.ihaves = k0.ihaves ∧
    r.1.requested = k0.requested ∧
    -- The counts of answers of every other peer stay, for every ID.
    (∀ q id, q ≠ src → countOf r.1.answered (q, id) = countOf k0.answered (q, id)) ∧
    -- For each ID, the count of the sender is at most the larger of its old count and the limit.
    (∀ id, countOf r.1.answered (src, id) ≤
      max (countOf k0.answered (src, id)) c.gossipRetransmission) ∧
    -- The IWANTs add answers to the sender, one per pair of an ID and a message in `a`.
    ∃ a : List (MessageId × Message), r.2.answers = o0.answers ++ a.map (src, ·.2) ∧
      -- The cache holds the message of each pair under its ID.
      (∀ x ∈ a, s.mcache.get x.1 = some x.2 ∧
        -- An IWANT of the list names that ID, in 20 bytes.
        ∃ w ∈ l, ∃ b ∈ w.messageIds, MessageId.ofBytes? b = some x.1) ∧
      -- For each ID, the count of the sender grows by the number of pairs of `a` with that ID.
      ∀ id, countOf r.1.answered (src, id) =
        countOf k0.answered (src, id) + (a.filter (·.1 = id)).length := by
  intro r
  -- The invariant of both folds, over the IWANTs and over the IDs of one of them.
  let P (ok : MessageId → Prop) (r : GossipCounts × RouterOutput) : Prop :=
    r.2.forward = o0.forward ∧ r.2.delivered = o0.delivered ∧ r.2.control = o0.control ∧
    r.1.ihaves = k0.ihaves ∧ r.1.requested = k0.requested ∧
    (∀ q id, q ≠ src → countOf r.1.answered (q, id) = countOf k0.answered (q, id)) ∧
    (∀ id, countOf r.1.answered (src, id) ≤
      max (countOf k0.answered (src, id)) c.gossipRetransmission) ∧
    ∃ a : List (MessageId × Message), r.2.answers = o0.answers ++ a.map (src, ·.2) ∧
      (∀ x ∈ a, s.mcache.get x.1 = some x.2 ∧ ok x.1) ∧
      ∀ id, countOf r.1.answered (src, id) =
        countOf k0.answered (src, id) + (a.filter (·.1 = id)).length
  have step : ∀ (ok : MessageId → Prop) (r : GossipCounts × RouterOutput) (id : MessageId), ok id →
      P ok r → P ok (answerId c src s r id) := by
    rintro ok ⟨k, o⟩ id hid ⟨h1, h2, h3, h4, h5, h6, h7, a, h8, h9, h10⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, ms, f1, f2, f3⟩ := answer_step src c s k o id
    refine ⟨e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, e5.trans h5,
      fun q id' hq => (e6 _ (by simp [hq])).trans (h6 q id' hq), fun id' => ?_,
      a ++ ms.map (id, ·), by rw [f1, h8]; simp, fun x hx => ?_, fun id' => ?_⟩
    · by_cases he : id' = id
      · subst he
        have := h7 id'
        omega
      · rw [e6 _ (by simp [he])]
        exact h7 id'
    · rcases List.mem_append.1 hx with hx | hx
      · exact h9 x hx
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
        exact ⟨f2 m hm, hid⟩
    · by_cases he : id' = id
      · subst he
        rw [f3, h10]
        simp [List.filter_append, List.filter_eq_self.2]
        omega
      · rw [e6 _ (by simp [he]), h10]
        simp [List.filter_append, List.filter_map, Function.comp_def, Ne.symm he]
  have init : ∀ ok, P ok (k0, o0) := fun ok =>
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ => Nat.le_max_left _ _, [], by simp,
      by simp, by simp⟩
  let ok (id : MessageId) : Prop := ∃ w ∈ l, ∃ b ∈ w.messageIds, MessageId.ofBytes? b = some id
  have H : P ok r := by
    refine foldl_inv l (P ok) (receiveIWant c src s) ?_ (init ok)
    intro r w hw hr
    unfold receiveIWant
    refine foldl_inv _ (P ok) (answerId c src s) (fun r id hid hr => step ok r id ?_ hr) hr
    rw [List.mem_eraseDups, List.mem_filterMap] at hid
    exact ⟨w, hw, hid⟩
  exact H

/-- The IDs of one IWANT never drop an answer already sent. -/
private theorem answer_fold_mono (c : ClientChoices) (s : RouterState) (ids : List MessageId)
    (a : GossipCounts × RouterOutput) {x : PeerId × Message} (hx : x ∈ a.2.answers) :
    x ∈ (ids.foldl (answerId c src s) a).2.answers :=
  foldl_inv ids (fun b : GossipCounts × RouterOutput => x ∈ b.2.answers) _ (fun ⟨k, o⟩ id _ h => by
    obtain ⟨-, -, -, -, -, -, -, l, f1, -⟩ := answer_step src c s k o id
    rw [f1]
    exact List.mem_append_left _ h) hx

/-- An ID of one IWANT, each listed once, is answered when the cache holds its message.

This needs its count for the sender below the limit before the IWANT. -/
private theorem answer_fold_mem (c : ClientChoices) (s : RouterState) {id : MessageId}
    {m : Message} (hm : s.mcache.get id = some m) :
    ∀ (ids : List MessageId) (a : GossipCounts × RouterOutput), ids.Nodup → id ∈ ids →
      countOf a.1.answered (src, id) < c.gossipRetransmission →
      (src, m) ∈ (ids.foldl (answerId c src s) a).2.answers := by
  intro ids
  induction ids with
  | nil => intro _ _ h; simp at h
  | cons x ids ih =>
    rintro ⟨k, o⟩ hnd hid hc
    obtain ⟨hx, hnd⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons]
    by_cases he : x = id
    · subst he
      refine answer_fold_mono src c s ids _ ?_
      have hr : answerId c src s (k, o) x = ({ k with
            answered := setCount k.answered (src, x) (countOf k.answered (src, x) + 1) },
          { o with answers := o.answers ++ [(src, m)] }) := by
        simp only [answerId, hm, Nat.not_le.mpr hc, ↓reduceIte]
      rw [hr]
      simp
    · have hid' : id ∈ ids := by
        rcases List.mem_cons.1 hid with h | h
        · exact absurd h.symm he
        · exact h
      obtain ⟨-, -, -, -, -, e6, -⟩ := answer_step src c s k o x
      exact ih _ hnd hid' (by
        rw [e6 _ (by simp [Ne.symm he])]
        exact hc)

/-- A GRAFT keeps what peers said of partial messages, and the peers listed for partial ones. -/
private theorem graft_partial (s : RouterState) (out : RouterOutput) (g : Graft) :
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).1.peerPartial =
      s.peerPartial ∧
    (receiveGraft p pruneBackoffS backoffMs now src negative (s, out) g).2.partialForward =
      out.partialForward := by
  rcases graft_cases p pruneBackoffS backoffMs now src negative s out g with
    ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> simp [h]

/-- A PRUNE keeps what peers said of partial messages. -/
private theorem prune_partial (s : RouterState) (e : List (PeerId × ScoreEvent)) (q : Prune) :
    (receivePrune pruneBackoffMs now src (s, e) q).1.peerPartial = s.peerPartial := by
  by_cases ht : q.topicId ∈ s.topics <;> simp [receivePrune, ht]

/-- An IHAVE keeps the peers listed for partial messages. -/
private theorem ihave_partials (s : RouterState) (a : GossipCounts × RouterOutput) (h : IHave) :
    (receiveIHave p c now src s a h).2.partialForward = a.2.partialForward := by
  obtain ⟨k, o⟩ := a
  unfold receiveIHave
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- An IWANT keeps the peers listed for partial messages. -/
private theorem iwant_partials (s : RouterState) (a : GossipCounts × RouterOutput) (w : IWant) :
    (receiveIWant c src s a w).2.partialForward = a.2.partialForward := by
  unfold receiveIWant
  refine foldl_inv _ (fun b : GossipCounts × RouterOutput =>
    b.2.partialForward = a.2.partialForward) _ ?_ rfl
  rintro ⟨k, o⟩ id - h
  unfold answerId
  dsimp only at h ⊢
  split
  · exact h
  · split
    · exact h
    · exact h

end Folds

/-- A GRAFT keeps the counts of gossip. -/
private theorem graft_counts (p : GossipsubParameters) (pruneBackoffS : UInt64)
    (backoffMs now : Nat) (src : PeerId) (negative : Bool)
    (a : RouterState × RouterOutput) (l : List Graft) :
    (l.foldl (receiveGraft p pruneBackoffS backoffMs now src negative) a).1.counts = a.1.counts :=
  foldl_inv l (fun b : RouterState × RouterOutput => b.1.counts = a.1.counts) _
    (fun ⟨s, o⟩ g _ h => by
    rcases graft_cases p pruneBackoffS backoffMs now src negative s o g with
      ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;>
      simpa [e] using h) rfl

/-- A PRUNE keeps the counts of gossip. -/
private theorem prune_counts (pruneBackoffMs now : Nat) (src : PeerId) (s : RouterState)
    (e : List (PeerId × ScoreEvent)) (l : List Prune) :
    (l.foldl (receivePrune pruneBackoffMs now src) (s, e)).1.counts = s.counts :=
  foldl_inv l (fun a : RouterState × List (PeerId × ScoreEvent) => a.1.counts = s.counts) _
    (fun r q _ h => by
    unfold receivePrune
    dsimp only
    split <;> exact h) rfl

/-- The IDONTWANTs of an RPC change only the IDs that peers do not want, and their counts. -/
private theorem receiveIDontWants_fields (c : ClientChoices) (now : Nat) (src : PeerId)
    (ds : List IDontWant) (x : RouterState) :
    ∃ dn k, receiveIDontWants c now src ds x =
      { x with counts := { x.counts with idontwants := k }, dontSend := dn } := by
  unfold receiveIDontWants
  dsimp only
  split
  · exact ⟨x.dontSend, x.counts.idontwants, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- What a peer said of partial messages reads only the partial modes and its own extensions. -/
private theorem partialOf_congr {s s' : RouterState} (q : PeerId)
    (h1 : s'.peerPartial = s.peerPartial)
    (h2 : s'.peerExtensions.lookup q = s.peerExtensions.lookup q) :
    partialOf s' q = partialOf s q := by
  funext t
  simp only [partialOf, advertisesPartial, h1, h2]

/-- Whether this node sends a peer partial messages reads only what the peer said of them. -/
private theorem getsPartial_congr (c : ClientChoices) {s s' : RouterState} (q : PeerId)
    (h1 : s'.peerPartial = s.peerPartial)
    (h2 : s'.peerExtensions.lookup q = s.peerExtensions.lookup q) :
    getsPartial c s' q = getsPartial c s q := by
  funext t
  simp only [getsPartial, partialOf_congr q h1 h2]

/-- Whether this node may send a peer parts metadata reads only what the peer said of them. -/
private theorem takesMetadata_congr (c : ClientChoices) {s s' : RouterState} (q : PeerId)
    (h1 : s'.peerPartial = s.peerPartial)
    (h2 : s'.peerExtensions.lookup q = s.peerExtensions.lookup q) :
    takesMetadata c s' q = takesMetadata c s q := by
  funext t
  simp only [takesMetadata, partialOf_congr q h1 h2]

/-- Subscription changes of one peer keep whether any other peer gets partial messages. -/
private theorem getsPartial_foldl_ne (c : ClientChoices) {src q : PeerId} (hq : q ≠ src)
    (l : List SubOpts) (s s' : RouterState)
    (h1 : s'.peerPartial = l.foldl (applyPartial src) s.peerPartial)
    (h2 : s'.peerExtensions.lookup q = s.peerExtensions.lookup q) :
    getsPartial c s' q = getsPartial c s q := by
  have hl : ∀ (l : List SubOpts) (m : List ((PeerId × String) × PartialMode)) (t : String),
      (l.foldl (applyPartial src) m).lookup (q, t) = m.lookup (q, t) := by
    intro l
    induction l with
    | nil => intro m t; rfl
    | cons a l ih =>
      intro m t
      rw [List.foldl_cons, ih]
      have h : (q, t) ≠ (src, a.topicId) := fun h => hq (Prod.mk.inj h).1
      have hb : ((q, t) == (src, a.topicId)) = false := by simpa using h
      unfold applyPartial
      split
      · exact List.lookup_filter_bne_of_ne _ h
      · simp [List.lookup, hb, List.lookup_filter_bne_of_ne _ h]
  funext t
  simp only [getsPartial, partialOf, advertisesPartial, h1, h2, hl]

section Rpc

variable (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
  (standing : PeerId → Standing) (msgId : Message → MessageId)
  (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState)

/-- The RPC of a peer that is not ignored is the chain of its folds, then its IDONTWANTs. -/
private theorem receiveRpc_eq_raw
    -- The router reads the RPC: its sender is not graylisted, or it is explicit.
    (h : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit)) :
    -- The states and outputs between the folds of the RPC.
    ∃ pt pp s1 a1 a2 s3 t,
      -- The topics of the sender after its subscription changes.
      pt = rpc.subscriptions.foldl (applySubscription src) s.peerTopics ∧
      -- What the sender says of partial messages after its subscription changes.
      pp = rpc.subscriptions.foldl (applyPartial src) s.peerPartial ∧
      -- The state with those topics and partial modes.
      s1 = { s with peerTopics := pt, peerPartial := pp } ∧
      -- The state and output after the messages.
      a1 = rpc.publish.foldl (receiveMessage p c msgId validate now src) (s1, {}) ∧
      -- The state and output after the GRAFTs.
      a2 = rpc.control.graft.foldl
        (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative) a1 ∧
      -- The state after the PRUNEs.
      s3 = (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (a2.1, [])).1 ∧
      -- The counts and output after the IHAVEs and IWANTs, unless the sender is below gossip.
      t = (if (standing src).belowGossip = true ∧ src ∉ s3.explicit then (s3.counts, a2.2)
        else rpc.control.iwant.foldl (receiveIWant c src s3)
          (rpc.control.ihave.foldl (receiveIHave p c now src s3) (s3.counts, a2.2))) ∧
      -- The state after the IDONTWANTs, with the extensions recorded from the RPC.
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1 =
        { receiveIDontWants c now src rpc.control.idontwant { s3 with counts := t.1 } with
          peerExtensions :=
            (receiveExtensions src rpc.control.extensions s.peerExtensions).1 } ∧
      -- The output, with the events of the PRUNEs, of a late Extensions and of partial data last.
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2 =
        { t.2 with
          events := t.2.events ++
            (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (a2.1, [])).2 ++
            (receiveExtensions src rpc.control.extensions s.peerExtensions).2 ++
            partialEvents c
              (advertisesPartial (receiveExtensions src rpc.control.extensions s.peerExtensions).1
                src) src rpc.partialMessage
          -- The partial message of the RPC is delivered when its sender advertised the extension.
          deliveredPartials :=
            if advertisesPartial (receiveExtensions src rpc.control.extensions s.peerExtensions).1
              src then rpc.partialMessage.toList.map (src, ·) else [] } := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp only [receiveRpc, h, ite_false]

/-- The RPC of a peer that is not ignored is the chain of its folds. -/
private theorem receiveRpc_eq
    -- The router reads the RPC: its sender is not graylisted, or it is explicit.
    (h : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit)) :
    -- The states and outputs between the folds, and the IDONTWANT fields at the end.
    ∃ pt pp s1 a1 a2 s3 t dn k,
      -- The topics of the sender after its subscription changes.
      pt = rpc.subscriptions.foldl (applySubscription src) s.peerTopics ∧
      -- What the sender says of partial messages after its subscription changes.
      pp = rpc.subscriptions.foldl (applyPartial src) s.peerPartial ∧
      -- The state with those topics and partial modes.
      s1 = { s with peerTopics := pt, peerPartial := pp } ∧
      -- The state and output after the messages.
      a1 = rpc.publish.foldl (receiveMessage p c msgId validate now src) (s1, {}) ∧
      -- The state and output after the GRAFTs.
      a2 = rpc.control.graft.foldl
        (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative) a1 ∧
      -- The state after the PRUNEs.
      s3 = (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (a2.1, [])).1 ∧
      -- The counts and output after the IHAVEs and IWANTs, unless the sender is below gossip.
      t = (if (standing src).belowGossip = true ∧ src ∉ s3.explicit then (s3.counts, a2.2)
        else rpc.control.iwant.foldl (receiveIWant c src s3)
          (rpc.control.ihave.foldl (receiveIHave p c now src s3) (s3.counts, a2.2))) ∧
      -- The state after the PRUNEs, with the tail's counts, new IDONTWANT fields and extensions.
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1 =
        { s3 with
          counts := { t.1 with idontwants := k }
          dontSend := dn
          peerExtensions := (receiveExtensions src rpc.control.extensions s.peerExtensions).1 } ∧
      -- The output, with the events of the PRUNEs, of a late Extensions and of partial data last.
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2 =
        { t.2 with
          events := t.2.events ++
            (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (a2.1, [])).2 ++
            (receiveExtensions src rpc.control.extensions s.peerExtensions).2 ++
            partialEvents c
              (advertisesPartial (receiveExtensions src rpc.control.extensions s.peerExtensions).1
                src) src rpc.partialMessage
          -- The partial message of the RPC is delivered when its sender advertised the extension.
          deliveredPartials :=
            if advertisesPartial (receiveExtensions src rpc.control.extensions s.peerExtensions).1
              src then rpc.partialMessage.toList.map (src, ·) else [] } := by
  have H := receiveRpc_eq_raw p c backoffMs pruneBackoffMs standing msgId validate now src rpc s h
  obtain ⟨pt, pp, s1, a1, a2, s3, t, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := H
  obtain ⟨dn, k, hk⟩ := receiveIDontWants_fields c now src rpc.control.idontwant
    { s3 with counts := t.1 }
  exact ⟨pt, pp, s1, a1, a2, s3, t, dn, k, e0, e1, e2, e3, e4, e5, e6, by rw [e7, hk], e8⟩

/-- The tail of an RPC keeps the forwards and deliveries, drops no control, and answers an IWANT. -/
private theorem tail_props (cond : Prop) [Decidable cond] (o : RouterOutput) (s3 : RouterState)
    (ctrl : Control) (t : GossipCounts × RouterOutput)
    -- When `cond` holds, `t` is the old counts and `o`, else the result of the gossip of `ctrl`.
    (ht : t = if cond then (s3.counts, o) else ctrl.iwant.foldl (receiveIWant c src s3)
      (ctrl.ihave.foldl (receiveIHave p c now src s3) (s3.counts, o))) :
    -- The forwards and the deliveries stay.
    t.2.forward = o.forward ∧
    t.2.delivered = o.delivered ∧
    -- Every control message already sent stays.
    (∀ x ∈ o.control, x ∈ t.2.control) ∧
    -- A new answer goes to the sender, with a cached message whose ID an IWANT of `ctrl` names.
    (∀ x ∈ t.2.answers, x ∈ o.answers ∨ (x.1 = src ∧ ∃ w ∈ ctrl.iwant, ∃ b ∈ w.messageIds, ∃ id,
      MessageId.ofBytes? b = some id ∧ s3.mcache.get id = some x.2)) ∧
    -- When `cond` holds, the counts and the output stay.
    (cond → t = (s3.counts, o)) ∧
    -- A new control message goes to the sender, for an IHAVE of `ctrl` on a joined topic.
    (∀ x ∈ t.2.control, x ∈ o.control ∨ (x.1 = src ∧ ∃ i ∈ ctrl.ihave, i.topicId ∈ s3.topics ∧
      -- It is one IWANT, whose IDs that IHAVE names.
      ∃ ids, x.2 = { iwant := [{ messageIds := ids }] } ∧ ∀ b ∈ ids, b ∈ i.messageIds ∧
        -- Each ID has 20 bytes and was not in the seen cache.
        ∃ id, MessageId.ofBytes? b = some id ∧
          s3.seen.contains now (p.seen_ttl * 1000) id = false)) ∧
    -- For every other peer, the counts of IHAVEs, of asked IDs and of answers stay.
    (∀ q, q ≠ src → countOf t.1.ihaves q = countOf s3.counts.ihaves q ∧
      countOf t.1.requested q = countOf s3.counts.requested q ∧
      ∀ id, countOf t.1.answered (q, id) = countOf s3.counts.answered (q, id)) ∧
    -- The count of IHAVEs of the sender is at most the larger of its old count and the cap.
    countOf t.1.ihaves src ≤ max (countOf s3.counts.ihaves src) c.maxIHaveMessages ∧
    -- The count of asked IDs of the sender is at most the larger of its old count and the cap.
    countOf t.1.requested src ≤ max (countOf s3.counts.requested src) c.maxIHaveLength ∧
    -- Each answer count of the sender is at most the larger of its old count and the limit.
    (∀ id, countOf t.1.answered (src, id) ≤
      max (countOf s3.counts.answered (src, id)) c.gossipRetransmission) ∧
    -- The tail adds control messages `new` after the old ones.
    (∃ new, t.2.control = o.control ++ new ∧
      -- The count of IHAVEs of the sender grows by at least the number of IWANTs in `new`.
      (new.flatMap (·.2.iwant)).length + countOf s3.counts.ihaves src ≤ countOf t.1.ihaves src ∧
      -- The count of asked IDs of the sender grows by the number of IDs that those IWANTs name.
      countOf t.1.requested src = countOf s3.counts.requested src +
        ((new.flatMap (·.2.iwant)).flatMap (·.messageIds)).length) ∧
    -- The tail adds answers to the sender, one per pair of an ID and a message in `a`.
    ∃ a : List (MessageId × Message), t.2.answers = o.answers ++ a.map (src, ·.2) ∧
      -- The cache holds the message of each pair under its ID.
      (∀ x ∈ a, s3.mcache.get x.1 = some x.2) ∧
      -- For each ID, the count of the sender grows by the number of pairs of `a` with that ID.
      ∀ id, countOf t.1.answered (src, id) =
        countOf s3.counts.answered (src, id) + (a.filter (·.1 = id)).length := by
  by_cases hb : cond
  · simp only [hb, ↓reduceIte] at ht
    subst ht
    exact ⟨rfl, rfl, fun x hx => hx, fun x hx => Or.inl hx, fun _ => rfl, fun x hx => Or.inl hx,
      fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, Nat.le_max_left _ _, Nat.le_max_left _ _,
      fun _ => Nat.le_max_left _ _, ⟨[], by simp, by simp, by simp⟩, [], by simp, by simp,
      by simp⟩
  · simp only [hb, ↓reduceIte] at ht
    subst ht
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, new, i8, i9, i10, i11⟩ :=
      ihave_fold p now src c s3 s3.counts o ctrl.ihave
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, a, w8, w9, w10⟩ := iwant_fold src c s3
      (ctrl.ihave.foldl (receiveIHave p c now src s3) (s3.counts, o)).1
      (ctrl.ihave.foldl (receiveIHave p c now src s3) (s3.counts, o)).2 ctrl.iwant
    refine ⟨w1.trans i1, w2.trans i2, fun x hx => ?_, fun x hx => ?_, fun h => absurd h hb,
      fun x hx => ?_, fun q hq => ?_, ?_, ?_, fun id => ?_, ⟨new, ?_, ?_, ?_⟩, a, ?_,
      fun x hx => (w9 x hx).1, fun id => ?_⟩
    · rw [w3, i8]; exact List.mem_append_left _ hx
    · rw [w8, i3] at hx
      rcases List.mem_append.1 hx with h | h
      · exact Or.inl h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        obtain ⟨hg, w, hw, b, hb', hid⟩ := (w9 y hy)
        exact Or.inr ⟨rfl, w, hw, b, hb', y.1, hid, hg⟩
    · rw [w3, i8] at hx
      rcases List.mem_append.1 hx with h | h
      · exact Or.inl h
      · exact Or.inr (i11 x h)
    · refine ⟨?_, ?_, fun id => ?_⟩
      · rw [w4]; exact (i5 q hq).1
      · rw [w5]; exact (i5 q hq).2
      · rw [w6 q id hq, i4]
    · rw [w4]; exact i6
    · rw [w5]; exact i7
    · have := w7 id
      rw [i4] at this
      exact this
    · rw [w3, i8]
    · rw [w4]; exact i9
    · rw [w5]; exact i10
    · rw [w8, i3]
    · rw [w10, i4]

/-- Everything that the theorems need of the result of an RPC that is not ignored. -/
private theorem receiveRpc_facts
    -- The router reads the RPC: its sender is not graylisted, or it is explicit.
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- `r` is any pair of a state and an output.
    (r : RouterState × RouterOutput)
    -- The state and output after the RPC are `r`.
    (hr : receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s = r) :
    -- A forward carries a message of the RPC, on a joined topic, with an unseen ID, and accepted.
    (∀ x ∈ r.2.forward, x.2 ∈ rpc.publish ∧ x.2.topic ∈ s.topics ∧
      s.seen.contains now (p.seen_ttl * 1000) (msgId x.2) = false ∧ validate x.2 = .accept) ∧
    -- A delivery is a message of the RPC, on a joined topic, with an unseen ID, and accepted.
    (∀ y ∈ r.2.delivered, y ∈ rpc.publish ∧ y.topic ∈ s.topics ∧
      s.seen.contains now (p.seen_ttl * 1000) (msgId y) = false ∧ validate y = .accept) ∧
    -- A peer of a mesh after the RPC was there before, or it is the sender, under the facts below.
    (∀ t q, q ∈ peersOf r.1.mesh t → q ∈ peersOf s.mesh t ∨
      -- The peer is the sender.
      (q = src ∧
        -- The topic is joined.
        t ∈ s.topics ∧
        -- The sender is not explicit.
        src ∉ s.explicit ∧
        -- The backoff of the sender for the topic ends at or before now.
        backoffEnd s.backoff t src ≤ now ∧
        -- The score of the sender is not negative.
        (standing src).negative = false ∧
        -- The mesh held fewer peers than the high bound, or the sender is outbound.
        ((peersOf s.mesh t).length < p.D_high ∨ src ∈ s.outbound) ∧
        -- A GRAFT of the RPC names the topic.
        ∃ g ∈ rpc.control.graft, g.topicId = t)) ∧
    -- A GRAFT from an explicit sender, or within its backoff for a joined topic, gets a PRUNE.
    (∀ g ∈ rpc.control.graft, (src ∈ s.explicit ∨
      (g.topicId ∈ s.topics ∧ now < backoffEnd s.backoff g.topicId src)) →
      ∃ b, (src, pruneOf g.topicId b) ∈ r.2.control) ∧
    -- The explicit peers stay.
    r.1.explicit = s.explicit ∧
    -- An answer goes to the sender, with a message cached after the RPC under an ID an IWANT names.
    (∀ x ∈ r.2.answers, x.1 = src ∧ ∃ w ∈ rpc.control.iwant, ∃ b ∈ w.messageIds, ∃ id,
      MessageId.ofBytes? b = some id ∧ r.1.mcache.get id = some x.2) ∧
    -- An IWANT goes to the sender, for an IHAVE of the RPC.
    (∀ x ∈ r.2.control, ∀ w ∈ x.2.iwant, x.1 = src ∧ ∃ i ∈ rpc.control.ihave,
      -- That IHAVE is on a joined topic.
      i.topicId ∈ s.topics ∧
      -- That IHAVE names each ID of the IWANT.
      ∀ b ∈ w.messageIds, b ∈ i.messageIds ∧
        -- Each such ID is a message ID of 20 bytes.
        ∃ id, MessageId.ofBytes? b = some id ∧
          -- That message ID is not in the seen cache.
          s.seen.contains now (p.seen_ttl * 1000) id = false) ∧
    -- A sender below the gossip threshold that is not explicit gets no answer and no IWANT.
    ((standing src).belowGossip = true → src ∉ s.explicit →
      r.2.answers = [] ∧ ∀ x ∈ r.2.control, x.2.iwant = []) := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, hpt, -, hs1, ha1, ha2, hs3, htl, hr1, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  rw [hr] at hr1 hr2
  subst hs1
  obtain ⟨⟨se, mc, e1, mono⟩, M1, M2, M3, M4⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  rw [← ha1] at e1 M1 M2 M3 M4
  have G := graft_fold p c.pruneBackoffS backoffMs now src (standing src).negative a1
    rpc.control.graft
  dsimp only at G
  rw [← ha2] at G
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11⟩ := G
  obtain ⟨P1, P2, P3, P4, P5⟩ := prune_fold pruneBackoffMs now src a2.1 [] rpc.control.prune
  rw [← hs3] at P1 P2 P3 P4 P5
  obtain ⟨T1, T2, T3, T4, T5, T6, -⟩ := tail_props p c now src _ a2.2 s3 rpc.control tl htl
  have hmesh1 : a1.1.mesh = s.mesh := by rw [e1]
  have htop1 : a1.1.topics = s.topics := by rw [e1]
  have hexp1 : a1.1.explicit = s.explicit := by rw [e1]
  have hbo1 : a1.1.backoff = s.backoff := by rw [e1]
  have hob1 : a1.1.outbound = s.outbound := by rw [e1]
  have hseen : ∀ id, s.seen.contains now (p.seen_ttl * 1000) id = true →
      s3.seen.contains now (p.seen_ttl * 1000) id = true := by
    intro id h
    rw [P4, G9, e1]
    exact mono id h
  have htop3 : s3.topics = s.topics := by rw [P1, G1, htop1]
  have hexp3 : s3.explicit = s.explicit := by rw [P2, G2, hexp1]
  rw [hr1, hr2]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [T1, G5] at hx
    exact M1 x hx
  · intro y hy
    rw [T2, G6] at hy
    exact M2 y hy
  · intro t q hq
    rcases G11 t q (P5 t q hq) with h | ⟨h1, h2, h3, h4, hng, h5, h6⟩
    · exact Or.inl (by simpa [hmesh1] using h)
    · refine Or.inr ⟨h1, ?_, ?_, ?_, hng, ?_, h6⟩
      · exact htop1 ▸ h2
      · exact hexp1 ▸ h3
      · exact hbo1 ▸ h4
      · simpa [hmesh1, hob1] using h5
  · intro g hg h
    obtain ⟨b, hb⟩ := graft_fold_prune p c.pruneBackoffS backoffMs now src (standing src).negative
      rpc.control.graft hg a1
      (by rw [hexp1, htop1, hbo1]; exact h)
    exact ⟨b, T3 _ (by rw [ha2]; exact hb)⟩
  · rw [hexp3]
  · intro x hx
    rcases T4 x hx with h | h
    · rw [G7, M4] at h
      simp at h
    · exact h
  · intro x hx w hw
    rcases T6 x hx with h | ⟨k1, i, hi, k2, ids, k3, k4⟩
    · rcases G10 x h with h | h
      · rw [M3] at h
        simp at h
      · rw [h] at hw
        simp at hw
    · rw [k3] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      refine ⟨k1, i, hi, htop3 ▸ k2, fun b hb => ?_⟩
      obtain ⟨hb1, id, hid, hc⟩ := k4 b hb
      refine ⟨hb1, id, hid, ?_⟩
      cases hh : s.seen.contains now (p.seen_ttl * 1000) id
      · rfl
      · rw [hseen id hh] at hc
        exact absurd hc (by simp)
  · intro hg hx
    have hc : (standing src).belowGossip = true ∧ src ∉ s3.explicit :=
      ⟨hg, by rw [hexp3]; exact hx⟩
    have e := T5 hc
    refine ⟨by rw [e]; dsimp only; rw [G7, M4], fun x hx => ?_⟩
    rw [e] at hx
    dsimp only at hx
    rcases G10 x hx with h | h
    · rw [M3] at h
      simp at h
    · exact h

/-- What an RPC that the graylist does not drop does to partial modes and partial forwards. -/
private theorem receiveRpc_partial_facts
    -- The router reads the RPC.
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit)) :
    -- The partial modes follow the subscription changes, in order.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.peerPartial =
      rpc.subscriptions.foldl (applyPartial src) s.peerPartial ∧
    -- Each peer listed for partial messages is not the sender, and gets them after the changes.
    ∀ x ∈ (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
        s).2.partialForward, x.1 ≠ src ∧ getsPartial c
          { s with peerPartial := rpc.subscriptions.foldl (applyPartial src) s.peerPartial }
          x.1 x.2 = true := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, hpp, hs1, ha1, ha2, hs3, htl, hr1, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  subst hs1
  obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  rw [← ha1] at e1
  have m1 := message_partialForward p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  rw [← ha1] at m1
  have g1 : a2.1.peerPartial = pp ∧ a2.2.partialForward = a1.2.partialForward := by
    rw [ha2]
    refine foldl_inv _ (fun a : RouterState × RouterOutput =>
      a.1.peerPartial = pp ∧ a.2.partialForward = a1.2.partialForward) _ ?_ ⟨by rw [e1], rfl⟩
    rintro ⟨s', o⟩ g - ⟨h1, h2⟩
    obtain ⟨k1, k2⟩ :=
      graft_partial p c.pruneBackoffS backoffMs now src (standing src).negative s' o g
    exact ⟨k1.trans h1, k2.trans h2⟩
  have p1 : s3.peerPartial = pp := by
    rw [hs3]
    refine foldl_inv _ (fun r : RouterState × List (PeerId × ScoreEvent) => r.1.peerPartial = pp)
      _ ?_ (b := (a2.1, [])) g1.1
    rintro ⟨r, e⟩ q _ h
    exact (prune_partial pruneBackoffMs now src r e q).trans h
  have t1 : tl.2.partialForward = a1.2.partialForward := by
    rw [htl]
    split
    · exact g1.2
    · refine foldl_inv _ (fun a : GossipCounts × RouterOutput =>
        a.2.partialForward = a1.2.partialForward) _
        (fun a w _ h => (iwant_partials c src s3 a w).trans h) ?_
      exact foldl_inv _ (fun a : GossipCounts × RouterOutput =>
        a.2.partialForward = a1.2.partialForward) _
        (fun a h _ e => (ihave_partials p c now src s3 a h).trans e) g1.2
  refine ⟨by rw [hr1]; exact p1.trans hpp, fun x hx => ?_⟩
  rw [hr2] at hx
  simp only at hx
  rw [t1] at hx
  obtain ⟨hne, hg⟩ := m1 x hx
  refine ⟨hne, ?_⟩
  rw [← hpp]
  exact hg

/-- An RPC that the graylist does not drop lists, after each delivery, the peers that want parts. -/
private theorem receiveRpc_partialForward_facts
    -- The router reads the RPC.
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit)) :
    -- The list holds, for each delivered message in order, its peers in order, with its topic.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s).2.partialForward =
      -- The peers are those of the mesh of its topic before the RPC, then the explicit peers.
      List.flatMap (fun m => ((peersOf s.mesh m.topic ++ s.explicit).filter fun q =>
        -- Each is not the sender, and wanted the message before the RPC.
        q != src && relaysTo p now s (msgId m) q &&
          -- Each gets partial messages on the topic, after the subscription changes of the RPC.
          getsPartial c { s with
            peerTopics := rpc.subscriptions.foldl (applySubscription src) s.peerTopics
            peerPartial := rpc.subscriptions.foldl (applyPartial src) s.peerPartial }
            q m.topic).map (·, m.topic))
        -- The delivered messages.
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.delivered
    := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, hpt, hpp, hs1, ha1, ha2, hs3, htl, hr1, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  subst hs1
  have F := message_fold_partialForward p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  rw [← ha1] at F
  have G := graft_fold p c.pruneBackoffS backoffMs now src (standing src).negative a1
    rpc.control.graft
  dsimp only at G
  rw [← ha2] at G
  obtain ⟨-, -, -, -, -, G6, -⟩ := G
  obtain ⟨-, T2, -⟩ := tail_props p c now src _ a2.2 s3 rpc.control tl htl
  have g1 : a2.2.partialForward = a1.2.partialForward := by
    rw [ha2]
    refine foldl_inv _ (fun a : RouterState × RouterOutput =>
      a.2.partialForward = a1.2.partialForward) _ ?_ rfl
    rintro ⟨s', o⟩ g - h
    exact (graft_partial p c.pruneBackoffS backoffMs now src (standing src).negative s' o g).2.trans
      h
  have t1 : tl.2.partialForward = a1.2.partialForward := by
    rw [htl]
    split
    · exact g1
    · refine foldl_inv _ (fun a : GossipCounts × RouterOutput =>
        a.2.partialForward = a1.2.partialForward) _
        (fun a w _ h => (iwant_partials c src s3 a w).trans h) ?_
      exact foldl_inv _ (fun a : GossipCounts × RouterOutput =>
        a.2.partialForward = a1.2.partialForward) _
        (fun a h _ e => (ihave_partials p c now src s3 a h).trans e) g1
  rw [hr2]
  dsimp only
  rw [t1, T2, G6, F]
  subst hpt hpp
  rfl

/-- What an RPC that the graylist does not drop does to the seen cache and to what it sends. -/
private theorem receiveRpc_seen_facts
    -- The router reads the RPC: its sender is not graylisted, or it is explicit.
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- `r` is any pair of a state and an output.
    (r : RouterState × RouterOutput)
    -- The state and output after the RPC are `r`.
    (hr : receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s = r) :
    -- It keeps the seen IDs, each at its time or later.
    (∀ id t, s.seen.Holds id t → r.1.seen.Holds id t) ∧
    -- It records the ID of each message it forwards or delivers, with the time of the RPC.
    (∀ x ∈ r.2.forward, r.1.seen.Holds (msgId x.2) now) ∧
    (∀ y ∈ r.2.delivered, r.1.seen.Holds (msgId y) now) ∧
    -- Each delivery goes to its old mesh and explicit peers, except the sender, that want it whole.
    r.2.forward = List.flatMap (fun m =>
      ((peersOf s.mesh m.topic ++ s.explicit).filter fun q =>
        q != src && relaysTo p now s (msgId m) q &&
          !getsPartial c { s with
            peerTopics := rpc.subscriptions.foldl (applySubscription src) s.peerTopics
            peerPartial := rpc.subscriptions.foldl (applyPartial src) s.peerPartial }
            q m.topic).map (·, m))
        r.2.delivered ∧
    -- With a positive lifetime of the seen cache, it delivers at most one message of each ID.
    (0 < p.seen_ttl → (r.2.delivered.map msgId).Nodup) := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, hpt, hpp, hs1, ha1, ha2, hs3, htl, hr1, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  rw [hr] at hr1 hr2
  subst hs1
  obtain ⟨S1, S2, S3, S4, S5⟩ := message_fold_seen p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  rw [← ha1] at S1 S2 S3 S4 S5
  have G := graft_fold p c.pruneBackoffS backoffMs now src (standing src).negative a1
    rpc.control.graft
  dsimp only at G
  rw [← ha2] at G
  obtain ⟨-, -, -, -, G5, G6, -, -, G9, -⟩ := G
  obtain ⟨-, -, -, P4, -⟩ := prune_fold pruneBackoffMs now src a2.1 [] rpc.control.prune
  rw [← hs3] at P4
  obtain ⟨T1, T2, -⟩ := tail_props p c now src _ a2.2 s3 rpc.control tl htl
  rw [hr1, hr2]
  dsimp only
  rw [P4, G9, T1, G5, T2, G6]
  subst hpt hpp
  exact ⟨S1, S2, S3, S4, S5⟩

/-- A GRAFT for a joined topic within the backoff of its sender puts the sender out of the mesh.

This needs a sender that is not explicit, in an RPC that the graylist does not drop. -/
private theorem receiveRpc_leave_facts
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit)) {g : Graft}
    (hg : g ∈ rpc.control.graft) (hx : src ∉ s.explicit) (ht : g.topicId ∈ s.topics)
    (hb : now < backoffEnd s.backoff g.topicId src) :
    src ∉ peersOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh
        g.topicId := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, hs3, htl, hr1, -⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  subst hs1
  obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp }
    rpc.publish
  rw [← ha1] at e1
  have L := graft_fold_leave p c.pruneBackoffS backoffMs now src (standing src).negative g.topicId
    rpc.control.graft a1
    (by rw [e1]; exact hb) (by rw [e1]; exact hx) (by rw [e1]; exact ht) (Or.inr ⟨g, hg, rfl⟩)
  rw [← ha2] at L
  obtain ⟨-, -, -, -, P5⟩ := prune_fold pruneBackoffMs now src a2.1 [] rpc.control.prune
  rw [← hs3] at P5
  rw [hr1]
  exact fun h => L (P5 _ _ h)

/-- What an RPC that the graylist does not drop does to the counts of gossip. -/
private theorem receiveRpc_count_facts
    -- The router reads the RPC: its sender is not graylisted, or it is explicit.
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- `r` is any pair of a state and an output.
    (r : RouterState × RouterOutput)
    -- The state and output after the RPC are `r`.
    (hr : receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s = r) :
    -- For every other peer, the counts of IHAVEs, of asked IDs and of answers stay.
    (∀ q, q ≠ src → countOf r.1.counts.ihaves q = countOf s.counts.ihaves q ∧
      countOf r.1.counts.requested q = countOf s.counts.requested q ∧
      ∀ id, countOf r.1.counts.answered (q, id) = countOf s.counts.answered (q, id)) ∧
    -- The count of IHAVEs of the sender is at most the larger of its old count and the cap.
    countOf r.1.counts.ihaves src ≤ max (countOf s.counts.ihaves src) c.maxIHaveMessages ∧
    -- The count of IHAVEs of the sender grows by at least the number of IWANTs sent.
    (r.2.control.flatMap (·.2.iwant)).length + countOf s.counts.ihaves src ≤
      countOf r.1.counts.ihaves src ∧
    -- The count of asked IDs of the sender is at most the larger of its old count and the cap.
    countOf r.1.counts.requested src ≤ max (countOf s.counts.requested src) c.maxIHaveLength ∧
    -- The count of asked IDs of the sender grows by the number of IDs that the IWANTs name.
    countOf r.1.counts.requested src = countOf s.counts.requested src +
      ((r.2.control.flatMap (·.2.iwant)).flatMap (·.messageIds)).length ∧
    -- Each answer count of the sender is at most the larger of its old count and the limit.
    (∀ id, countOf r.1.counts.answered (src, id) ≤
      max (countOf s.counts.answered (src, id)) c.gossipRetransmission) ∧
    -- The answers go to the sender, one per pair of an ID and a message in `a`.
    ∃ a : List (MessageId × Message), r.2.answers = a.map (src, ·.2) ∧
      -- The cache after the RPC holds the message of each pair under its ID.
      (∀ x ∈ a, r.1.mcache.get x.1 = some x.2) ∧
      -- For each ID, the count of the sender grows by the number of pairs of `a` with that ID.
      ∀ id, countOf r.1.counts.answered (src, id) =
        countOf s.counts.answered (src, id) + (a.filter (·.1 = id)).length := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, hs3, htl, hr1, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  rw [hr] at hr1 hr2
  subst hs1
  obtain ⟨⟨se, mc, e1, -⟩, -, -, M3, M4⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  rw [← ha1] at e1 M3 M4
  have G := graft_fold p c.pruneBackoffS backoffMs now src (standing src).negative a1
    rpc.control.graft
  dsimp only at G
  rw [← ha2] at G
  obtain ⟨-, -, -, -, -, -, G7, -, -, G10, -⟩ := G
  have hc3 : s3.counts = s.counts := by
    rw [hs3, prune_counts, ha2, graft_counts, e1]
  have hnone : a2.2.control.flatMap (·.2.iwant) = [] := by
    refine List.flatMap_eq_nil_iff.2 fun x hx => ?_
    rcases G10 x hx with h | h
    · rw [M3] at h
      simp at h
    · exact h
  have hans : a2.2.answers = [] := by rw [G7, M4]
  obtain ⟨-, -, -, -, -, -, T7, T8, T9, T10, ⟨new, T11, T12, T13⟩, a, T14, T15, T16⟩ :=
    tail_props p c now src _ a2.2 s3 rpc.control tl htl
  rw [hc3] at T7 T8 T9 T10 T12 T13 T16
  rw [hr1, hr2]
  dsimp only
  refine ⟨T7, T8, ?_, T9, ?_, T10, a, ?_, T15, T16⟩
  · rw [T11, List.flatMap_append, hnone]; simpa using T12
  · rw [T11, List.flatMap_append, hnone]; simpa using T13
  · rw [T14, hans]; simp

/-- An IWANT gets the message of an ID it names, when the cache holds it and the limit allows. -/
theorem receiveRpc_answer_mem
    -- The router reads the RPC: its sender is not graylisted, or it is explicit.
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- The router reads its gossip: the sender is not below the gossip threshold, or is explicit.
    (hg : ¬ ((standing src).belowGossip = true ∧ src ∉ s.explicit))
    -- The RPC holds one IWANT, `w`.
    {w : IWant} (hw : rpc.control.iwant = [w])
    -- The IWANT names the bytes `b`.
    {b : ByteArray} (hb : b ∈ w.messageIds)
    -- They are the 20 bytes of the ID `id`.
    {id : MessageId} (hid : MessageId.ofBytes? b = some id)
    -- `m` is any message.
    {m : Message}
    -- After the RPC, the cache holds the message `m` under that ID.
    (hm : (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s).1.mcache.get id = some m)
    -- Before the RPC, the count of answers of that ID to the sender is below the limit.
    (hc : countOf s.counts.answered (src, id) < c.gossipRetransmission) :
    -- The sender gets `m` in answer.
    (src, m) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.answers
    := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, hs3, htl, hr1, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  rw [hr1] at hm
  rw [hr2]
  subst hs1
  obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  rw [← ha1] at e1
  have hc3 : s3.counts = s.counts := by
    rw [hs3, prune_counts, ha2, graft_counts, e1]
  have hx3 : s3.explicit = s.explicit := by
    obtain ⟨P1, P2, -⟩ := prune_fold pruneBackoffMs now src a2.1 [] rpc.control.prune
    have G := graft_fold p c.pruneBackoffS backoffMs now src (standing src).negative a1
      rpc.control.graft
    dsimp only at G
    rw [← ha2] at G
    rw [hs3, P2, G.2.1, e1]
  have hg3 : ¬ ((standing src).belowGossip = true ∧ src ∉ s3.explicit) := by rwa [hx3]
  simp only [hg3, ↓reduceIte] at htl
  subst htl
  obtain ⟨-, -, -, i4, -⟩ := ihave_fold p now src c s3 s3.counts a2.2 rpc.control.ihave
  rw [hw, List.foldl_cons, List.foldl_nil]
  unfold receiveIWant
  refine answer_fold_mem src c s3 hm _ _ List.nodup_eraseDups ?_ ?_
  · rw [List.mem_eraseDups, List.mem_filterMap]
    exact ⟨b, hb, hid⟩
  · rw [i4, hc3]
    exact hc

end Rpc

variable (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
  (standing : PeerId → Standing) (msgId : Message → MessageId)
  (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState)

/-- The extensions of each peer after one RPC: those before, and the first ones of a new sender. -/
theorem receiveExtensions_fst (src : PeerId) (ext : Option ControlExtensions)
    (known : List (PeerId × Option ControlExtensions)) :
    (receiveExtensions src ext known).1 =
      if (known.lookup src).isSome then known else (src, ext) :: known := by
  unfold receiveExtensions
  split <;> rename_i hl <;> simp [hl]

/-- The RPC of a graylisted peer that is not explicit sends nothing and names no event.

It changes nothing but the recorded extensions, which it records when it is the first RPC. -/
theorem receiveRpc_graylist (hg : (standing src).belowGraylist = true) (hx : src ∉ s.explicit) :
    receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s =
      ({ s with peerExtensions :=
          if (s.peerExtensions.lookup src).isSome then s.peerExtensions
          else (src, rpc.control.extensions) :: s.peerExtensions }, {}) := by
  rw [← receiveExtensions_fst]
  unfold receiveRpc
  cases receiveExtensions src rpc.control.extensions s.peerExtensions
  simp [hg, hx]

/-- An RPC records its extensions when it is the first RPC of its sender, and else changes none.

This holds whether the router reads the RPC or ignores it. -/
theorem receiveRpc_peerExtensions_eq :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
      rpc s).1.peerExtensions =
      if (s.peerExtensions.lookup src).isSome then s.peerExtensions
      else (src, rpc.control.extensions) :: s.peerExtensions := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
  · obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hr1, -⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    rw [hr1, ← receiveExtensions_fst]

/-- An RPC changes the recorded extensions of no peer other than its sender. -/
theorem receiveRpc_peerExtensions_lookup_ne {q : PeerId} (hq : q ≠ src) :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
      rpc s).1.peerExtensions.lookup q = s.peerExtensions.lookup q := by
  rw [receiveRpc_peerExtensions_eq]
  have hb : (q == src) = false := by simpa using hq
  split
  · rfl
  · simp [List.lookup, hb]

/-- Only a message of the RPC that its validation accepted is forwarded or delivered. -/
theorem receiveRpc_forward_accept {q : PeerId} {m : Message}
    -- The RPC forwards `m` to `q`, or delivers `m`.
    (h : (q, m) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward ∨
      m ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now
          src rpc s).2.delivered) :
    -- The message is one of the RPC.
    m ∈ rpc.publish ∧
      -- Its topic was joined.
      m.topic ∈ s.topics ∧
      -- Its ID was not in the seen cache before the RPC.
      s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false ∧
      -- Its validation accepted it.
      validate m = .accept := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2] at h
    simp at h
  · obtain ⟨F, D, -⟩ := receiveRpc_facts p c backoffMs pruneBackoffMs standing msgId validate now
      src rpc s hn _ rfl
    rcases h with h | h
    · exact F _ h
    · exact D _ h

/-- A peer is in the mesh of a topic after the RPC only if it was there, or every rule let it in. -/
theorem receiveRpc_mesh {t : String} {q : PeerId}
    -- The peer `q` is in the mesh of `t` after the RPC.
    (h : q ∈ peersOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh t) :
    -- It was in the mesh before the RPC.
    q ∈ peersOf s.mesh t ∨
      -- Or it is the sender.
      (q = src ∧
        -- The topic was joined.
        t ∈ s.topics ∧
        -- The sender is not explicit.
        src ∉ s.explicit ∧
        -- The backoff of the sender for the topic had ended at or before now.
        backoffEnd s.backoff t src ≤ now ∧
        -- The score of the sender is not negative.
        (standing src).negative = false ∧
        -- The mesh held fewer peers than the high bound before the RPC, or the sender is outbound.
        ((peersOf s.mesh t).length < p.D_high ∨ src ∈ s.outbound) ∧
        -- A GRAFT of the RPC names the topic.
        ∃ g ∈ rpc.control.graft, g.topicId = t) := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2] at h
    exact Or.inl h
  · obtain ⟨-, -, M, -⟩ := receiveRpc_facts p c backoffMs pruneBackoffMs standing msgId validate now
      src rpc s hn _ rfl
    exact M t q h

/-- A peer within its backoff for a topic, and outside its mesh, stays outside it. -/
theorem receiveRpc_graft_backoff {t : String} {q : PeerId} (hb : now < backoffEnd s.backoff t q)
    (hm : q ∉ peersOf s.mesh t) :
    q ∉ peersOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh t := by
  intro hq
  rcases receiveRpc_mesh p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hq with
    h | ⟨rfl, -, -, h2, -⟩
  · exact hm h
  · omega

/-- A peer with a negative score, outside the mesh of a topic, stays outside it. -/
theorem receiveRpc_graft_negative {t : String} {q : PeerId} (hn : (standing q).negative = true)
    (hm : q ∉ peersOf s.mesh t) :
    q ∉ peersOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh t := by
  intro hq
  rcases receiveRpc_mesh p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hq with
    h | ⟨rfl, -, -, -, h, -⟩
  · exact hm h
  · simp [hn] at h

/-- A GRAFT from an explicit peer gets a PRUNE.

So does a GRAFT for a joined topic within the backoff of its sender.

This holds for every RPC that the graylist does not drop. -/
theorem receiveRpc_graft_prune {g : Graft} (hg : g ∈ rpc.control.graft)
    (hn : ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    (h : src ∈ s.explicit ∨ (g.topicId ∈ s.topics ∧ now < backoffEnd s.backoff g.topicId src)) :
    ∃ b, (src, pruneOf g.topicId b) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
        s).2.control := by
  obtain ⟨-, -, -, P, -⟩ := receiveRpc_facts p c backoffMs pruneBackoffMs standing msgId validate
    now src rpc s hn _ rfl
  exact P g hg h

/-- A GRAFT for a joined topic that the score or the outbound quota declines gets a PRUNE. -/
private theorem receiveRpc_graft_declined_prune {g : Graft}
    -- The GRAFT `g` is one of the RPC.
    (hg : g ∈ rpc.control.graft)
    -- The score of the sender is negative, or the mesh is at `D_hi` or above and it is inbound.
    (hd : (standing src).negative = true ∨
      (p.D_high ≤ (peersOf s.mesh g.topicId).length ∧ src ∉ s.outbound))
    -- The sender is not below the graylist threshold.
    (hl : (standing src).belowGraylist = false)
    -- The sender is not explicit.
    (hx : src ∉ s.explicit)
    -- The topic of the GRAFT is joined.
    (ht : g.topicId ∈ s.topics)
    -- The backoff of the sender for the topic ends at or before now.
    (hb : backoffEnd s.backoff g.topicId src ≤ now)
    -- The sender is not in the mesh of the topic.
    (hm : src ∉ peersOf s.mesh g.topicId) :
    -- The RPC answers with a PRUNE that carries the pruning backoff of the client choices.
    (src, pruneOf g.topicId c.pruneBackoffS) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.control ∧
      -- After the RPC, the backoff of the sender ends at now plus that backoff or later.
      now + c.pruneBackoffS.toNat * 1000 ≤
        backoffEnd
          (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.backoff
          g.topicId src := by
  have hn' : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit) := by simp [hl]
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, hs3, htl, hr1, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn'
  subst hs1
  obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp }
    rpc.publish
  rw [← ha1] at e1
  have G := graft_fold_declined p c.pruneBackoffS backoffMs now src (standing src).negative
    rpc.control.graft ⟨g, hg, rfl⟩ a1 (by rw [e1]; exact hd) (by rw [e1]; exact hx)
    (by rw [e1]; exact ht) (by rw [e1]; exact hb) (by rw [e1]; exact hm)
  rw [← ha2] at G
  obtain ⟨-, -, T3, -⟩ := tail_props p c now src _ a2.2 s3 rpc.control tl htl
  refine ⟨?_, ?_⟩
  · rw [hr2]
    exact T3 _ G.1
  · rw [hr1]
    -- The PRUNEs of the RPC never shorten a backoff.
    have P := prune_fold_backoff_mono pruneBackoffMs now src a2.1 [] rpc.control.prune g.topicId
    rw [← hs3] at P
    exact Nat.le_trans G.2 P

/-- A GRAFT from a peer with a negative score, for a joined topic, gets a PRUNE with a backoff.

The peer is not explicit or graylisted, and is in neither its backoff nor the mesh of the topic.

The PRUNE carries the pruning backoff of the client choices.

After the RPC, the backoff of the peer for the topic ends at now plus that backoff or later. -/
theorem receiveRpc_graft_negative_prune {g : Graft}
    -- The GRAFT `g` is one of the RPC.
    (hg : g ∈ rpc.control.graft)
    -- The score of the sender is negative.
    (hn : (standing src).negative = true)
    -- The sender is not below the graylist threshold.
    (hl : (standing src).belowGraylist = false)
    -- The sender is not explicit.
    (hx : src ∉ s.explicit)
    -- The topic of the GRAFT is joined.
    (ht : g.topicId ∈ s.topics)
    -- The backoff of the sender for the topic ends at or before now.
    (hb : backoffEnd s.backoff g.topicId src ≤ now)
    -- The sender is not in the mesh of the topic.
    (hm : src ∉ peersOf s.mesh g.topicId) :
    -- The RPC answers with a PRUNE that carries the pruning backoff of the client choices.
    (src, pruneOf g.topicId c.pruneBackoffS) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.control ∧
      -- After the RPC, the backoff of the sender ends at now plus that backoff or later.
      now + c.pruneBackoffS.toNat * 1000 ≤
        backoffEnd
          (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.backoff
          g.topicId src :=
  receiveRpc_graft_declined_prune p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
    hg (Or.inl hn) hl hx ht hb hm

/-- A GRAFT from an inbound peer, for a joined topic with `D_hi` mesh peers or more, gets a PRUNE.

The peer is not explicit or graylisted, and is in neither its backoff nor the mesh of the topic.

The PRUNE carries the pruning backoff of the client choices.

After the RPC, the backoff of the peer for the topic ends at now plus that backoff or later. -/
theorem receiveRpc_graft_quota_prune {g : Graft}
    -- The GRAFT `g` is one of the RPC.
    (hg : g ∈ rpc.control.graft)
    -- The mesh of the topic holds `D_hi` peers or more.
    (hq : p.D_high ≤ (peersOf s.mesh g.topicId).length)
    -- The sender is not an outbound peer.
    (ho : src ∉ s.outbound)
    -- The sender is not below the graylist threshold.
    (hl : (standing src).belowGraylist = false)
    -- The sender is not explicit.
    (hx : src ∉ s.explicit)
    -- The topic of the GRAFT is joined.
    (ht : g.topicId ∈ s.topics)
    -- The backoff of the sender for the topic ends at or before now.
    (hb : backoffEnd s.backoff g.topicId src ≤ now)
    -- The sender is not in the mesh of the topic.
    (hm : src ∉ peersOf s.mesh g.topicId) :
    -- The RPC answers with a PRUNE that carries the pruning backoff of the client choices.
    (src, pruneOf g.topicId c.pruneBackoffS) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.control ∧
      -- After the RPC, the backoff of the sender ends at now plus that backoff or later.
      now + c.pruneBackoffS.toNat * 1000 ≤
        backoffEnd
          (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.backoff
          g.topicId src :=
  receiveRpc_graft_declined_prune p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
    hg (Or.inr ⟨hq, ho⟩) hl hx ht hb hm

/-- An RPC keeps the explicit peers. -/
theorem receiveRpc_explicit_eq :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.explicit =
      s.explicit := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
  · obtain ⟨-, -, -, -, E, -⟩ := receiveRpc_facts p c backoffMs pruneBackoffMs standing msgId
      validate now src rpc s hn _ rfl
    exact E

/-- If no explicit peer is in a mesh before the RPC, none is after it. -/
theorem receiveRpc_explicit (h : ∀ t, ∀ q ∈ peersOf s.mesh t, q ∉ s.explicit) :
    ∀ t, ∀ q ∈ peersOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh t,
      q ∉ (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
        s).1.explicit := by
  intro t q hq
  rw [receiveRpc_explicit_eq]
  rcases receiveRpc_mesh p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hq with
    h' | ⟨rfl, -, h2, -⟩
  · exact h t q h'
  · exact h2

/-- Every message sent in answer to an IWANT goes to the sender of the RPC.

The IWANT named its ID, and the message cache after the RPC holds the message under that ID. -/
theorem receiveRpc_iwant {q : PeerId} {m : Message}
    (h : (q, m) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.answers) :
    q = src ∧ ∃ w ∈ rpc.control.iwant, ∃ b ∈ w.messageIds, ∃ id,
      MessageId.ofBytes? b = some id ∧
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mcache.get
          id = some m := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2] at h
    simp at h
  · obtain ⟨-, -, -, -, -, A, -⟩ := receiveRpc_facts p c backoffMs pruneBackoffMs standing msgId
      validate now src rpc s hn _ rfl
    exact A _ h

/-- Every IWANT goes to the sender of the RPC, and answers an IHAVE for a joined topic.

Each ID it asks for was in that IHAVE, has 20 bytes, and was unseen before the RPC. -/
theorem receiveRpc_ihave {q : PeerId} {ctl : Control} {w : IWant}
    (h : (q, ctl) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.control)
    (hw : w ∈ ctl.iwant) :
    q = src ∧ ∃ i ∈ rpc.control.ihave, i.topicId ∈ s.topics ∧ ∀ b ∈ w.messageIds,
      b ∈ i.messageIds ∧ ∃ id, MessageId.ofBytes? b = some id ∧
        s.seen.contains now (p.seen_ttl * 1000) id = false := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2] at h
    simp at h
  · obtain ⟨-, -, -, -, -, -, I, -⟩ := receiveRpc_facts p c backoffMs pruneBackoffMs standing msgId
      validate now src rpc s hn _ rfl
    exact I _ h w hw

/-- A peer below the gossip threshold that is not explicit gets no IWANT and no IWANT answer. -/
theorem receiveRpc_gossip (hg : (standing src).belowGossip = true) (hx : src ∉ s.explicit) :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.answers =
        [] ∧
      ∀ x ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.control,
        x.2.iwant = [] := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    simp
  · obtain ⟨-, -, -, -, -, -, -, K⟩ := receiveRpc_facts p c backoffMs pruneBackoffMs standing msgId
      validate now src rpc s hn _ rfl
    exact K hg hx

/-- A GRAFT within the backoff of its sender puts the sender out of the mesh of its topic.

This needs a joined topic and a sender that is neither explicit nor graylisted. -/
theorem receiveRpc_graft_backoff_leave {g : Graft} (hg : g ∈ rpc.control.graft)
    (hl : (standing src).belowGraylist = false) (hx : src ∉ s.explicit)
    (ht : g.topicId ∈ s.topics) (hb : now < backoffEnd s.backoff g.topicId src) :
    src ∉ peersOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh
        g.topicId :=
  receiveRpc_leave_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
    (by simp [hl]) hg hx ht hb

/-- Every ID that the seen cache holds at a time before an RPC, it holds at that time after it. -/
theorem receiveRpc_seen {id : MessageId} {t : Nat} (he : s.seen.Holds id t) :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.seen.Holds
      id t := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    exact he
  · exact (receiveRpc_seen_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hn _ rfl).1 id t he

/-- A message that an RPC forwards or delivers has its ID in the seen cache after the RPC. -/
theorem receiveRpc_forward_seen {q : PeerId} {m : Message}
    -- The RPC forwards `m` to `q`, or delivers `m`.
    (h : (q, m) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward ∨
      m ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now
          src rpc s).2.delivered) :
    -- The seen cache after the RPC holds the ID of `m`, at the time of the RPC or later.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.seen.Holds
      (msgId m) now := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2] at h
    simp at h
  · obtain ⟨-, F, D, -⟩ := receiveRpc_seen_facts p c backoffMs pruneBackoffMs standing msgId
      validate now src rpc s hn _ rfl
    rcases h with h | h
    · exact F _ h
    · exact D _ h

/-- An RPC neither forwards nor delivers a message whose ID is in the seen cache.

This holds while the ID is held at a time younger than the lifetime of the cache. -/
theorem receiveRpc_seen_skip {id : MessageId} {t₀ : Nat} (he : s.seen.Holds id t₀)
    (ht : now < t₀ + p.seen_ttl * 1000) {q : PeerId} {m : Message} (hid : msgId m = id) :
    (q, m) ∉
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward ∧
      m ∉
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.delivered
    := by
  have hc : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = true := by
    rw [hid]
    exact Cache.contains_of_holds _ he ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (receiveRpc_forward_accept p c backoffMs pruneBackoffMs standing msgId validate now src
      rpc s (Or.inl h)).2.2.1
    simp [hc] at this
  · have := (receiveRpc_forward_accept p c backoffMs pruneBackoffMs standing msgId validate now src
      rpc s (q := q) (Or.inr h)).2.2.1
    simp [hc] at this

/-- After an RPC forwards or delivers a message, no later RPC forwards or delivers its ID. -/
theorem receiveRpc_forward_once {q : PeerId} {m : Message}
    -- The first RPC forwards `m` to `q`, or delivers `m`.
    (h : (q, m) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward ∨
      m ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.delivered)
    -- Any RPCs may come between, with any sender, parameters, choices, message ID and validation.
    (steps : List (RouterState → RouterState))
    -- Each step is the reading of one RPC, with any arguments.
    (hsteps : ∀ f ∈ steps, ∃ (p' : GossipsubParameters) (c' : ClientChoices)
      (backoffMs' pruneBackoffMs' : Nat)
      (standing' : PeerId → Standing) (msgId' : Message → MessageId)
      (validate' : Message → ValidationResult) (now' : Nat) (src' : PeerId) (rpc' : Rpc),
      f = fun r => (receiveRpc p' c' backoffMs' pruneBackoffMs' standing' msgId' validate' now'
        src' rpc' r).1)
    -- The state `s'` follows the first RPC and the steps between, in order.
    {s' : RouterState} (hs' : s' = steps.foldl (fun r f => f r)
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1)
    -- The last RPC takes any other arguments, but the parameters and ID function of the first.
    (c' : ClientChoices) (backoffMs' pruneBackoffMs' : Nat) (standing' : PeerId → Standing)
    (validate' : Message → ValidationResult) (now' : Nat) (src' : PeerId) (rpc' : Rpc)
    -- It comes less than the lifetime of the seen cache after the first.
    (ht : now' < now + p.seen_ttl * 1000)
    -- The message `m'` has the ID of `m`.
    {q' : PeerId} {m' : Message} (hid : msgId m' = msgId m) :
    -- The last RPC does not forward `m'` to `q'`.
    (q', m') ∉
        (receiveRpc p c' backoffMs' pruneBackoffMs' standing' msgId validate' now' src' rpc'
          s').2.forward ∧
      -- The last RPC does not deliver `m'`.
      m' ∉
        (receiveRpc p c' backoffMs' pruneBackoffMs' standing' msgId validate' now' src' rpc'
          s').2.delivered := by
  have he := receiveRpc_forward_seen p c backoffMs pruneBackoffMs standing msgId validate now src
    rpc s h
  have he' : s'.seen.Holds (msgId m) now := by
    rw [hs']
    exact foldl_inv steps (fun r : RouterState => r.seen.Holds (msgId m) now)
      (fun r f => f r) (fun r f hf hr => by
        obtain ⟨p', c', b', pb', st', mi', v', n', sr', r', rfl⟩ := hsteps f hf
        exact receiveRpc_seen p' c' b' pb' st' mi' v' n' sr' r' r hr) he
  exact receiveRpc_seen_skip p c' backoffMs' pruneBackoffMs' standing' msgId validate' now' src'
    rpc' _ he' ht hid

/-- An RPC forwards each message it delivers to the mesh of its topic and the explicit peers. -/
theorem receiveRpc_forward_delivered :
    -- The forwards are, for each delivered message in order, its peers in order.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward =
      List.flatMap (fun m =>
        -- The peers are those of the mesh of its topic before the RPC, then the explicit peers.
        ((peersOf s.mesh m.topic ++ s.explicit).filter fun q =>
          -- Each is not the sender, and wanted the message before the RPC.
          q != src && relaysTo p now s (msgId m) q &&
            -- Each gets no partial messages on the topic, in the state before the RPC.
            !getsPartial c s q m.topic).map (·, m))
        -- The delivered messages.
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.delivered
    := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    rfl
  · rw [(receiveRpc_seen_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hn _ rfl).2.2.2.1]
    congr 1
    funext m
    congr 1
    apply List.filter_congr
    intro q _
    by_cases hq : q = src
    · simp [hq]
    · rw [getsPartial_foldl_ne c hq rpc.subscriptions s { s with
        peerTopics := rpc.subscriptions.foldl (applySubscription src) s.peerTopics
        peerPartial := rpc.subscriptions.foldl (applyPartial src) s.peerPartial } rfl rfl]

/-- An RPC keeps whether this node sends partial messages to each peer other than its sender. -/
theorem receiveRpc_getsPartial_ne {q : PeerId} (hq : q ≠ src) (t : String) :
    getsPartial c (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1
      q t = getsPartial c s q t := by
  have h2 := receiveRpc_peerExtensions_lookup_ne p c backoffMs pruneBackoffMs standing msgId
    validate now src rpc s hq
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · have h1 : (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
        s).1.peerPartial = s.peerPartial := by
      rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
        hn.1 hn.2]
    exact congrFun (getsPartial_congr c q h1 h2) t
  · exact congrFun (getsPartial_foldl_ne c hq rpc.subscriptions s _
      (receiveRpc_partial_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
        hn).1 h2) t

/-- An RPC lists for partial messages, after each delivered message, the peers it skipped. -/
theorem receiveRpc_partialForward_delivered :
    -- The list holds, for each delivered message in order, its peers in order, with its topic.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s).2.partialForward =
      List.flatMap (fun m =>
        -- The peers are those of the mesh of its topic before the RPC, then the explicit peers.
        ((peersOf s.mesh m.topic ++ s.explicit).filter fun q =>
          -- Each is not the sender, and wanted the message before the RPC.
          q != src && relaysTo p now s (msgId m) q &&
            -- Each gets partial messages on the topic, in the state before the RPC.
            getsPartial c s q m.topic).map (·, m.topic))
        -- The delivered messages.
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.delivered
    := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    rfl
  · rw [receiveRpc_partialForward_facts p c backoffMs pruneBackoffMs standing msgId validate now src
      rpc s hn]
    congr 1
    funext m
    congr 1
    apply List.filter_congr
    intro q _
    by_cases hq : q = src
    · simp [hq]
    · rw [getsPartial_foldl_ne c hq rpc.subscriptions s { s with
        peerTopics := rpc.subscriptions.foldl (applySubscription src) s.peerTopics
        peerPartial := rpc.subscriptions.foldl (applyPartial src) s.peerPartial } rfl rfl]

/-- An RPC delivers at most one message of each ID.

It needs a positive lifetime of the seen cache. -/
theorem receiveRpc_delivered_nodup (hp : 0 < p.seen_ttl) :
    ((receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.delivered.map
      msgId).Nodup := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    exact List.nodup_nil
  · exact (receiveRpc_seen_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hn _ rfl).2.2.2.2 hp

/-- An RPC keeps each mesh free of a repeated peer.

It needs no mesh to hold a peer twice before the RPC. -/
theorem receiveRpc_mesh_nodup (h : ∀ t, (peersOf s.mesh t).Nodup) (t : String) :
    (peersOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now
        src rpc s).1.mesh t).Nodup
    := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    exact h t
  · obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, hs3, htl, hr1, -⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    subst hs1
    obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
      { s with peerTopics := pt, peerPartial := pp }
      rpc.publish
    rw [← ha1] at e1
    have h1 : ∀ t, (peersOf a1.1.mesh t).Nodup := by rw [e1]; exact h
    have h2 : ∀ t, (peersOf a2.1.mesh t).Nodup := by
      rw [ha2]
      refine foldl_inv _ (fun a : RouterState × RouterOutput => ∀ t,
        (peersOf a.1.mesh t).Nodup) _ ?_ h1
      rintro ⟨s', o⟩ g - hs'
      exact graft_step_nodup p c.pruneBackoffS backoffMs now src (standing src).negative s' o g hs'
    rw [hr1, hs3]
    exact foldl_inv _ (fun r : RouterState × List (PeerId × ScoreEvent) =>
        ∀ t, (peersOf r.1.mesh t).Nodup) _
      (fun r q _ hr => prune_step_nodup pruneBackoffMs now src r.1 r.2 q hr) (b := (a2.1, [])) h2 t

/-- An RPC keeps the fanout, and changes the topics of the peers only by its subscriptions. -/
private theorem receiveRpc_lists :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.fanout =
      s.fanout ∧
    ((receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.peerTopics =
        s.peerTopics ∨
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.peerTopics =
        rpc.subscriptions.foldl (applySubscription src) s.peerTopics) := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    exact ⟨rfl, Or.inl rfl⟩
  · obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, hpt, -, hs1, ha1, ha2, hs3, htl, hr1, -⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    subst hs1
    obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
      { s with peerTopics := pt, peerPartial := pp }
      rpc.publish
    rw [← ha1] at e1
    have h1 : a1.1.fanout = s.fanout ∧ a1.1.peerTopics = pt := by
      rw [e1]
      exact ⟨rfl, rfl⟩
    have h2 : a2.1.fanout = s.fanout ∧ a2.1.peerTopics = pt := by
      rw [ha2]
      refine foldl_inv _ (fun a : RouterState × RouterOutput => a.1.fanout = s.fanout ∧
        a.1.peerTopics = pt) _ ?_ h1
      rintro ⟨s', o⟩ g - ⟨hf, hp⟩
      obtain ⟨-, -, -, -, -, -, -, -, gf, gp⟩ :=
        graft_fields p c.pruneBackoffS backoffMs now src (standing src).negative s' o g
      exact ⟨gf.trans hf, gp.trans hp⟩
    have h3 : s3.fanout = s.fanout ∧ s3.peerTopics = pt := by
      rw [hs3]
      refine foldl_inv _ (fun r : RouterState × List (PeerId × ScoreEvent) =>
        r.1.fanout = s.fanout ∧ r.1.peerTopics = pt) _ ?_ (b := (a2.1, [])) h2
      rintro ⟨r, e⟩ q _ ⟨hf, hp⟩
      obtain ⟨-, -, -, -, qf, qp, -⟩ := prune_step pruneBackoffMs now src r e q
      exact ⟨qf.trans hf, qp.trans hp⟩
    rw [hr1]
    exact ⟨h3.1, Or.inr (h3.2.trans hpt)⟩

/-- An RPC keeps the fanout. -/
theorem receiveRpc_fanout :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.fanout =
      s.fanout :=
  (receiveRpc_lists p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1

/-- An RPC keeps each peer listed at most once among the topics of the peers.

It needs each peer to be listed at most once before the RPC. -/
theorem receiveRpc_peerTopics_nodup (h : (s.peerTopics.map (·.1)).Nodup) :
    ((receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s).1.peerTopics.map (·.1)).Nodup := by
  rcases (receiveRpc_lists p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2
    with e | e <;> rw [e]
  · exact h
  · exact foldl_inv _ (fun pt : List (PeerId × List String) => (pt.map (·.1)).Nodup) _
      (fun pt sub _ hpt => applySubscription_nodup src pt sub hpt) h

/-- Distinct messages, each sent to a list of peers that repeats none, give distinct pairs. -/
private theorem pairs_nodup (ts : Message → List PeerId) (l : List Message) (hl : l.Nodup)
    (ht : ∀ m ∈ l, (ts m).Nodup) : (l.flatMap fun m => (ts m).map (·, m)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun x y hxy e => hxy (Prod.mk.inj e).1) (ht a List.mem_cons_self),
      ih hl fun m hm => ht m (List.mem_cons_of_mem _ hm), fun x hx y hy hxy => ?_⟩
    subst hxy
    simp only [List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨q, -, rfl⟩ := hx
    obtain ⟨m, hm, q', -, e⟩ := hy
    exact ha ((Prod.mk.inj e).2 ▸ hm)

/-- An RPC sends each message it forwards at most once to each peer.

It needs a positive lifetime of the seen cache, and no mesh holding a peer twice before the RPC.

It also needs each explicit peer to be listed once and to be outside every mesh. -/
theorem receiveRpc_forward_nodup (hp : 0 < p.seen_ttl) (hm : ∀ t, (peersOf s.mesh t).Nodup)
    (hx : s.explicit.Nodup) (hd : ∀ t, ∀ q ∈ peersOf s.mesh t, q ∉ s.explicit) :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward.Nodup
    := by
  rw [receiveRpc_forward_delivered]
  refine pairs_nodup _ _ (List.Pairwise.of_map msgId (fun a b h e => h (congrArg msgId e))
    (receiveRpc_delivered_nodup p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hp)) fun m _ => List.Pairwise.filter _ ?_
  rw [← List.Nodup, List.nodup_append]
  refine ⟨hm _, hx, fun a ha b hb hab => ?_⟩
  subst hab
  exact hd _ a ha hb

/-- An RPC changes the counts of gossip of its sender only. -/
theorem receiveRpc_counts_other {q : PeerId}
    -- The peer `q` is not the sender.
    (hq : q ≠ src) :
    -- The count of IHAVEs of `q` stays.
    countOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).1.counts.ihaves q = countOf s.counts.ihaves q ∧
      -- The count of asked IDs of `q` stays.
      countOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).1.counts.requested q = countOf s.counts.requested q ∧
      -- The count of answers to `q` stays, for every ID.
      ∀ id, countOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).1.counts.answered (q, id) = countOf s.counts.answered (q, id) := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hn.1 hn.2]
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · exact (receiveRpc_count_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s hn _ rfl).1 q hq

/-- An RPC reads IHAVEs of its sender only up to the cap per heartbeat, and counts them. -/
theorem receiveRpc_ihave_count :
    -- The count of IHAVEs of the sender is at most the larger of its old count and the cap.
    countOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).1.counts.ihaves src ≤ max (countOf s.counts.ihaves src) c.maxIHaveMessages ∧
      -- It grows by at least the number of IWANTs that the RPC sends.
      ((receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).2.control.flatMap (·.2.iwant)).length + countOf s.counts.ihaves src ≤
        countOf
          (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
            s).1.counts.ihaves src := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hn.1 hn.2]
    exact ⟨Nat.le_max_left _ _, by simp⟩
  · obtain ⟨-, I1, I2, -⟩ := receiveRpc_count_facts p c backoffMs pruneBackoffMs standing msgId
      validate now src rpc s hn _ rfl
    exact ⟨I1, I2⟩

/-- An RPC counts every ID that its IWANTs ask the sender for, and asks for none past the cap. -/
theorem receiveRpc_requested :
    -- The count of asked IDs of the sender grows by the number of IDs that the IWANTs name.
    countOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).1.counts.requested src = countOf s.counts.requested src +
        (((receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).2.control.flatMap (·.2.iwant)).flatMap (·.messageIds)).length ∧
      -- The count of asked IDs of the sender is at most the larger of its old count and the cap.
      countOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).1.counts.requested src ≤ max (countOf s.counts.requested src) c.maxIHaveLength := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hn.1 hn.2]
    exact ⟨by simp, Nat.le_max_left _ _⟩
  · obtain ⟨-, -, -, R1, R2, -⟩ := receiveRpc_count_facts p c backoffMs pruneBackoffMs standing
      msgId validate now src rpc s hn _ rfl
    exact ⟨R2, R1⟩

/-- An RPC counts each message it sends the sender in answer to an IWANT, under its ID. -/
theorem receiveRpc_answered :
    -- Each answer count of the sender is at most the larger of its old count and the limit.
    (∀ id, countOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).1.counts.answered (src, id) ≤
      max (countOf s.counts.answered (src, id)) c.gossipRetransmission) ∧
    -- The answers go to the sender, one per pair of an ID and a message in `a`.
    ∃ a : List (MessageId × Message),
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.answers =
        a.map (src, ·.2) ∧
      -- The cache after the RPC holds the message of each pair under its ID.
      (∀ x ∈ a, (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
        s).1.mcache.get x.1 = some x.2) ∧
      -- For each ID, the count of the sender grows by the number of pairs of `a` with that ID.
      ∀ id, countOf
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).1.counts.answered (src, id) =
        countOf s.counts.answered (src, id) + (a.filter (·.1 = id)).length := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hn.1 hn.2]
    exact ⟨fun _ => Nat.le_max_left _ _, [], rfl, by simp, by simp⟩
  · obtain ⟨-, -, -, -, -, A1, A2⟩ := receiveRpc_count_facts p c backoffMs pruneBackoffMs standing
      msgId validate now src rpc s hn _ rfl
    exact ⟨A1, A2⟩

section Replies

/-- Filtering the elements of a list with their prefixes, for one more element at the end. -/
private theorem filterMap_zipIdx_take_append {α β : Type} (f : List α → α → Option β)
    (xs : List α) (a : α) :
    (xs ++ [a]).zipIdx.filterMap (fun x => f ((xs ++ [a]).take x.2) x.1) =
      xs.zipIdx.filterMap (fun x => f (xs.take x.2) x.1) ++ (f xs a).toList := by
  rw [List.zipIdx_append, List.filterMap_append]
  congr 1
  · apply EthLib.Base.filterMap_congr
    rintro ⟨b, i⟩ hi
    obtain ⟨_, h, _⟩ := List.mem_zipIdx hi
    dsimp only
    rw [List.take_append_of_le_length (by omega : i ≤ xs.length)]
  · simp only [Nat.zero_add, List.zipIdx_cons, List.filterMap_cons,
      List.take_append_of_le_length (Nat.le_refl xs.length), List.take_length]
    cases f xs a <;> rfl

/-- The answers to the IDs `ids` in order: an ID gets its cached message while below the limit. -/
private def iwantReplies (cache : MessageCache) (src : PeerId) (limit : Nat)
    (old : MessageId → Nat) (ids : List MessageId) : List (PeerId × Message) :=
  ids.zipIdx.filterMap fun x =>
    if old x.1 + (ids.take x.2).count x.1 < limit then
      (cache.get x.1).map (src, ·)
    else none

/-- The answers to the IDs `ids`, then to one more ID. -/
private theorem iwantReplies_append (cache : MessageCache) (src : PeerId) (limit : Nat)
    (old : MessageId → Nat) (ids : List MessageId) (a : MessageId) :
    iwantReplies cache src limit old (ids ++ [a]) = iwantReplies cache src limit old ids ++
      (if old a + ids.count a < limit then ((cache.get a).map (src, ·)).toList else []) := by
  have h := filterMap_zipIdx_take_append (fun prev id =>
    if old id + prev.count id < limit then (cache.get id).map (src, ·) else none) ids a
  rw [iwantReplies, h]
  by_cases ok : old a + ids.count a < limit <;> simp only [ok, ↓reduceIte] <;> rfl

/-- The count of answers of an ID after the IDs `ids`: its occurrences add while below the limit.

It stays when the cache does not hold the ID. -/
private def answeredAfter (cache : MessageCache) (limit : Nat) (old : MessageId → Nat)
    (ids : List MessageId) (id : MessageId) : Nat :=
  old id + if (cache.get id).isSome then min (limit - old id) (ids.count id) else 0

/-- For a cached ID, the capped count after `ids` is below the limit exactly when the sum is. -/
private theorem answeredAfter_lt_iff (cache : MessageCache) (limit : Nat) (old : MessageId → Nat)
    (ids : List MessageId) (id : MessageId) (m : Message) (hit : cache.get id = some m) :
    answeredAfter cache limit old ids id < limit ↔ old id + ids.count id < limit := by
  simp only [answeredAfter, hit, Option.isSome_some, ↓reduceIte]
  omega

/-- The IDs `ids` of IWANTs keep the deliveries, and give the answers and counts in closed form. -/
private theorem answerId_foldl_eq (c : ClientChoices) (src : PeerId) (s : RouterState)
    (k : GossipCounts) (o : RouterOutput) (ids : List MessageId) :
    -- The counts of answers to the sender before the IDs.
    let old := fun id => countOf k.answered (src, id)
    -- The counts and output after the IDs.
    let r := ids.foldl (answerId c src s) (k, o)
    -- The deliveries stay.
    r.2.delivered = o.delivered ∧
    -- The answers to the IDs follow the old answers.
    r.2.answers = o.answers ++ iwantReplies s.mcache src c.gossipRetransmission old ids ∧
    -- The count of answers of each ID to the sender.
    ∀ id, countOf r.1.answered (src, id) =
      answeredAfter s.mcache c.gossipRetransmission old ids id := by
  intro old
  rw [← List.reverse_reverse ids]
  generalize ids.reverse = rev
  induction rev with
  | nil =>
    refine ⟨rfl, by simp [iwantReplies], fun id => ?_⟩
    simp [answeredAfter, old]
  | cons a rev ih =>
    rw [List.reverse_cons, List.foldl_append, iwantReplies_append]
    generalize hx : rev.reverse.foldl (answerId c src s) (k, o) = acc at ih ⊢
    obtain ⟨k', o'⟩ := acc
    obtain ⟨sent, answers, counted⟩ := ih
    dsimp only at sent answers counted
    have other (b : MessageId) (h : b ≠ a) :
        countOf k'.answered (src, b) =
          answeredAfter s.mcache c.gossipRetransmission old (rev.reverse ++ [a]) b := by
      rw [counted]
      simp [answeredAfter, List.count_append, Ne.symm h]
    simp only [List.foldl_cons, List.foldl_nil, answerId]
    cases hit : s.mcache.get a with
    | none =>
      refine ⟨sent, by simp [answers], fun id => ?_⟩
      by_cases h : id = a
      · subst id
        rw [counted]
        simp [answeredAfter, hit]
      · exact other id h
    | some m =>
      dsimp only
      have elig := answeredAfter_lt_iff s.mcache c.gossipRetransmission old rev.reverse a m hit
      by_cases allow : old a + rev.reverse.count a < c.gossipRetransmission
      · have lt : countOf k'.answered (src, a) < c.gossipRetransmission :=
          (counted a).symm ▸ elig.mpr allow
        simp only [ite_eq_right (Nat.not_le_of_lt lt), ite_eq_left allow]
        refine ⟨sent, ?_, fun id => ?_⟩
        · rw [answers, List.append_assoc]
          rfl
        · by_cases h : id = a
          · subst id
            rw [countOf_setCount_self, counted]
            simp only [answeredAfter, hit, Option.isSome_some, ↓reduceIte, List.count_append,
              List.count_singleton_self]
            omega
          · rw [countOf_setCount_ne _ _ (by simp [h])]
            exact other id h
      · have ge : c.gossipRetransmission ≤ countOf k'.answered (src, a) :=
          (counted a).symm ▸ Nat.le_of_not_gt (mt elig.mp allow)
        simp only [ite_eq_left ge, ite_eq_right allow, List.append_nil]
        refine ⟨sent, answers, fun id => ?_⟩
        by_cases h : id = a
        · subst id
          rw [counted]
          simp only [answeredAfter, hit, Option.isSome_some, ↓reduceIte, List.count_append,
            List.count_singleton_self]
          omega
        · exact other id h

/-- Whether an ID is seen: in the seen cache, or the ID of a message of `xs` on a joined topic.

A lifetime of zero makes no inserted ID seen. -/
private def seenBefore (s : RouterState) (msgId : Message → MessageId) (now ttl : Nat)
    (xs : List Message) (id : MessageId) : Bool :=
  s.seen.contains now ttl id ||
    (decide (0 < ttl) && xs.any fun m => decide (m.topic ∈ s.topics ∧ id = msgId m))

/-- An ID is seen after one more message when it was seen, or it is the ID of that message. -/
private theorem seenBefore_append (s : RouterState) (msgId : Message → MessageId) (now ttl : Nat)
    (xs : List Message) (m : Message) (id : MessageId) :
    seenBefore s msgId now ttl (xs ++ [m]) id = true ↔
      seenBefore s msgId now ttl xs id = true ∨ (m.topic ∈ s.topics ∧ id = msgId m ∧ 0 < ttl) := by
  simp only [seenBefore, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases t : 0 < ttl <;> simp [t, or_assoc]

/-- The message `m` after the messages `xs`, if delivered: joined topic, new ID and accepted. -/
private def deliverAfter (s : RouterState) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now ttl : Nat) (xs : List Message) (m : Message) :
    Option Message :=
  if m.topic ∉ s.topics ∨ seenBefore s msgId now ttl xs (msgId m) then none
  else if validate m = .accept then some m else none

/-- The delivered messages of the list `xs`, each read after the messages before it. -/
private def deliveries (s : RouterState) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now ttl : Nat) (xs : List Message) :=
  xs.zipIdx.filterMap fun x => deliverAfter s msgId validate now ttl (xs.take x.2) x.1

/-- The delivered messages of a list, then of one more message. -/
private theorem deliveries_append (s : RouterState) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now ttl : Nat) (xs : List Message) (m : Message) :
    deliveries s msgId validate now ttl (xs ++ [m]) =
      deliveries s msgId validate now ttl xs ++
        (deliverAfter s msgId validate now ttl xs m).toList :=
  filterMap_zipIdx_take_append (deliverAfter s msgId validate now ttl) xs m

/-- The fold of the messages delivers them in closed form, and caches each delivered one. -/
private theorem message_fold_deliveries (p : GossipsubParameters) (c : ClientChoices)
    (msgId : Message → MessageId) (validate : Message → ValidationResult) (now : Nat)
    (src : PeerId) (s : RouterState) (xs : List Message) :
    -- The state and output after the messages.
    let r := xs.foldl (receiveMessage p c msgId validate now src) (s, {})
    -- The delivered messages in closed form.
    let sent := deliveries s msgId validate now (p.seen_ttl * 1000) xs
    -- The topics stay.
    r.1.topics = s.topics ∧
    -- The seen cache holds the IDs seen before the fold, and those of joined messages.
    (∀ id, r.1.seen.contains now (p.seen_ttl * 1000) id = true ↔
      seenBefore s msgId now (p.seen_ttl * 1000) xs id = true) ∧
    -- The fold delivers `sent`.
    r.2.delivered = sent ∧
    -- The message cache gets each delivered message, in order.
    r.1.mcache = sent.foldl (fun cache m => cache.put (msgId m) m) s.mcache := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = rev
  induction rev with
  | nil => simp [seenBefore, deliveries]
  | cons m rev ih =>
    rw [List.reverse_cons, List.foldl_append]
    generalize rev.reverse.foldl (receiveMessage p c msgId validate now src) (s, {}) = a at ih ⊢
    obtain ⟨x, out⟩ := a
    obtain ⟨topics, seen, sent, cache⟩ := ih
    dsimp only at topics seen sent cache
    have skip : (m.topic ∉ x.topics ∨ x.seen.contains now (p.seen_ttl * 1000) (msgId m)) ↔
        (m.topic ∉ s.topics ∨
          seenBefore s msgId now (p.seen_ttl * 1000) rev.reverse (msgId m)) := by
      rw [topics, seen]
    simp only [List.foldl_cons, List.foldl_nil, receiveMessage, deliveries_append, deliverAfter]
    by_cases old : m.topic ∉ s.topics ∨
        seenBefore s msgId now (p.seen_ttl * 1000) rev.reverse (msgId m)
    · simp only [ite_eq_left (skip.mpr old), ite_eq_left old, Option.toList_none,
        List.append_nil]
      refine ⟨topics, fun id => ?_, sent, cache⟩
      rw [seen, seenBefore_append]
      apply (or_iff_left_of_imp ?_).symm
      rintro ⟨inTopic, rfl, _⟩
      exact old.resolve_left (fun outside => outside inTopic)
    · have joined : m.topic ∈ s.topics := Classical.byContradiction (fun h => old (.inl h))
      have updated (id : MessageId) :
          (x.seen.insert now (msgId m)).contains now (p.seen_ttl * 1000) id = true ↔
            seenBefore s msgId now (p.seen_ttl * 1000) (rev.reverse ++ [m]) id = true := by
        rw [Cache.contains_insert_eq, seen, seenBefore_append]
        simp [joined]
      simp only [ite_eq_right (mt skip.mp old), ite_eq_right old]
      cases validate m <;>
        simp only [reduceCtorEq, ↓reduceIte, Option.toList_none, Option.toList_some,
          List.append_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, sent, cache] <;>
        exact ⟨topics, updated, by trivial, by trivial⟩

/-- The IDs that the IWANTs of a control message ask for: per IWANT, its 20-byte IDs, each once. -/
private def iwantIds (ctrl : Control) : List MessageId :=
  ctrl.iwant.flatMap fun w => (w.messageIds.filterMap MessageId.ofBytes?).eraseDups

/-- One RPC gives its deliveries, cache, answers and answer counts from the state before it. -/
private theorem receiveRpc_replies_facts :
    -- The router and output after the RPC.
    let r := receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
    -- The delivered messages: none from a graylisted sender that is not explicit.
    let ms := if (standing src).belowGraylist = true ∧ src ∉ s.explicit then []
      else deliveries s msgId validate now (p.seen_ttl * 1000) rpc.publish
    -- The IDs asked for: none from a sender below either threshold, unless explicit.
    let ids := if ((standing src).belowGraylist = true ∨ (standing src).belowGossip = true) ∧
        src ∉ s.explicit then [] else iwantIds rpc.control
    -- The counts of answers to the sender before the RPC.
    let old := fun id => countOf s.counts.answered (src, id)
    -- The delivered messages are `ms`.
    r.2.delivered = ms ∧
    -- The message cache gets each of them, in order.
    r.1.mcache = ms.foldl (fun cache m => cache.put (msgId m) m) s.mcache ∧
    -- The answers to the IDs, read against the cache after the RPC.
    r.2.answers = iwantReplies r.1.mcache src c.gossipRetransmission old ids ∧
    -- The count of answers of each ID to the sender.
    ∀ id, countOf r.1.counts.answered (src, id) =
      answeredAfter r.1.mcache c.gossipRetransmission old ids id := by
  intro r ms ids old
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · have hr := receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src
      rpc s hn.1 hn.2
    have hi : ids = [] := ite_eq_left_of_eq_true _ _ (eq_true ⟨.inl hn.1, hn.2⟩)
    have hm : ms = [] := ite_eq_left_of_eq_true _ _ (eq_true hn)
    simp only [r]
    rw [hi, hm, hr]
    exact ⟨rfl, rfl, by simp [iwantReplies], fun id => by simp [answeredAfter, old]⟩
  obtain ⟨pt, pp, s1, a1, a2, s3, t, _dn, _k, -, -, hs1, ha1, ha2, hs3, ht, hr1, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  subst hs1
  have hms : ms = deliveries s msgId validate now (p.seen_ttl * 1000) rpc.publish :=
    ite_eq_right_of_eq_false _ _ (eq_false hn)
  -- The messages: the delivered ones, and the counts and explicit peers that stay.
  obtain ⟨⟨se, mc, e1, -⟩, -, -, -, noAnswer⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  obtain ⟨-, -, delivered, cached⟩ := message_fold_deliveries p c msgId validate now src
    { s with peerTopics := pt, peerPartial := pp } rpc.publish
  rw [← ha1] at e1 noAnswer delivered cached
  -- The GRAFTs and PRUNEs keep the explicit peers, the cache, the deliveries and the answers.
  obtain ⟨-, gx, -, gm, -, gd, ga, -⟩ :=
    graft_fold p c.pruneBackoffS backoffMs now src (standing src).negative a1 rpc.control.graft
  rw [← ha2] at gx gm gd ga
  obtain ⟨-, px, pm, -⟩ := prune_fold pruneBackoffMs now src a2.1 [] rpc.control.prune
  rw [← hs3] at px pm
  have hc3 : s3.counts = s.counts := by
    rw [hs3, prune_counts, ha2, graft_counts, e1]
  have hx3 : s3.explicit = s.explicit := by
    rw [px, gx, e1]
  have hm3 : s3.mcache = ms.foldl (fun cache m => cache.put (msgId m) m) s.mcache := by
    rw [pm, gm, cached, hms]
    rfl
  have hd2 : a2.2.delivered = ms := by
    rw [gd, delivered, hms]
    rfl
  have hmr : r.1.mcache = s3.mcache := by
    simp only [r, hr1]
  have hcr : r.1.counts.answered = t.1.answered := by
    simp only [r, hr1]
  have hor : r.2.delivered = t.2.delivered ∧ r.2.answers = t.2.answers := by
    simp only [r, hr2, and_self]
  rw [hmr, hcr, hor.1, hor.2, hm3]
  rw [hm3] at hmr
  rw [hx3] at ht
  by_cases quiet : (standing src).belowGossip = true ∧ src ∉ s.explicit
  · have hi : ids = [] := ite_eq_left_of_eq_true _ _ (eq_true ⟨.inr quiet.1, quiet.2⟩)
    rw [ht, ite_eq_left_of_eq_true _ _ (eq_true quiet), hi]
    refine ⟨hd2, rfl, by rw [ga, noAnswer]; simp [iwantReplies], fun id => ?_⟩
    simp [answeredAfter, old, hc3]
  · have hi : ids = iwantIds rpc.control := ite_eq_right_of_eq_false _ _ (eq_false (by
      rintro ⟨h | h, hx⟩
      · exact hn ⟨h, hx⟩
      · exact quiet ⟨h, hx⟩))
    rw [ht, ite_eq_right_of_eq_false _ _ (eq_false quiet), hi]
    -- The IHAVEs keep the answers, their counts and the deliveries.
    obtain ⟨-, id1, ia1, ik1, -⟩ := ihave_fold p now src c s3 s3.counts a2.2 rpc.control.ihave
    generalize rpc.control.ihave.foldl (receiveIHave p c now src s3) (s3.counts, a2.2) = st
      at id1 ia1 ik1 ⊢
    obtain ⟨k, o⟩ := st
    have h := answerId_foldl_eq c src s3 k o (iwantIds rpc.control)
    dsimp only at h id1 ia1 ik1
    unfold iwantIds at h
    rw [List.foldl_flatMap] at h
    rw [ik1, hc3, ia1, ga, noAnswer, List.nil_append, id1, hd2, hm3] at h
    unfold iwantIds
    exact ⟨h.1, rfl, h.2.1, h.2.2⟩

/-- The messages that an RPC delivers, in order: its new, accepted publications on joined topics. -/
theorem receiveRpc_delivered_eq :
    -- The messages that the RPC delivers.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.delivered =
      -- None from a graylisted sender that is not explicit.
      if (standing src).belowGraylist = true ∧ src ∉ s.explicit then [] else
        -- Otherwise each publication `x.1` at index `x.2`, in order.
        rpc.publish.zipIdx.filterMap fun x =>
          -- Its ID is seen: cached, or with a positive lifetime, in an earlier joined publication.
          let seen := s.seen.contains now (p.seen_ttl * 1000) (msgId x.1) ||
            (decide (0 < p.seen_ttl * 1000) && (rpc.publish.take x.2).any fun prev =>
              decide (prev.topic ∈ s.topics ∧ msgId x.1 = msgId prev))
          -- It is delivered when its topic is joined, its ID is new and it is accepted.
          if x.1.topic ∉ s.topics ∨ seen then none
          else if validate x.1 = .accept then some x.1 else none :=
  (receiveRpc_replies_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc
    s).1

/-- An RPC caches each message it delivers, in order, and changes the message cache no other way. -/
theorem receiveRpc_mcache_eq :
    -- The message cache after the RPC.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mcache =
      -- Each delivered message, put in order into the old cache.
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
        s).2.delivered.foldl (fun cache m => cache.put (msgId m) m) s.mcache := by
  obtain ⟨d, m, -⟩ :=
    receiveRpc_replies_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
  rw [d]
  exact m

/-- The answers of an RPC to its IWANTs, in the order of their IDs. -/
theorem receiveRpc_answers_eq :
    -- The router and output after the RPC.
    let r := receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
    -- The IDs read: none from a sender below the graylist or gossip threshold, unless explicit.
    let ids := if ((standing src).belowGraylist = true ∨ (standing src).belowGossip = true) ∧
        src ∉ s.explicit then []
      -- Otherwise, per IWANT, the IDs of 20 bytes, each once.
      else rpc.control.iwant.flatMap fun w => (w.messageIds.filterMap MessageId.ofBytes?).eraseDups
    -- Each ID `x.1` at index `x.2`, in order.
    r.2.answers = ids.zipIdx.filterMap fun x =>
      -- Its old count plus its earlier occurrences stays below the limit.
      if countOf s.counts.answered (src, x.1) + (ids.take x.2).count x.1 <
          c.gossipRetransmission then
        -- Then the sender gets the message that the cache holds, if any.
        (r.1.mcache.get x.1).map (src, ·)
      else none :=
  (receiveRpc_replies_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc
    s).2.2.1

/-- The count of answers of an ID to the sender of an RPC: its asks add while below the limit. -/
theorem receiveRpc_answered_eq (id : MessageId) :
    -- The router after the RPC.
    let r := (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1
    -- The IDs read, as in the answers.
    let ids := if ((standing src).belowGraylist = true ∨ (standing src).belowGossip = true) ∧
        src ∉ s.explicit then []
      else rpc.control.iwant.flatMap fun w => (w.messageIds.filterMap MessageId.ofBytes?).eraseDups
    -- The old count.
    let old := countOf s.counts.answered (src, id)
    countOf r.counts.answered (src, id) = old +
      -- It grows by the occurrences of the ID while below the limit, when the cache holds it.
      if (r.mcache.get id).isSome then min (c.gossipRetransmission - old) (ids.count id) else 0 :=
  (receiveRpc_replies_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc
    s).2.2.2 id

end Replies

section IDontWant

/-- The looked-up IDs of a peer, after the IDs of one peer are replaced. -/
private theorem dontSendOf_cons (l : List (PeerId × SeenCache)) (src q : PeerId) (x : SeenCache) :
    dontSendOf ((src, x) :: l.filter (·.1 != src)) q = if q = src then x else dontSendOf l q := by
  unfold dontSendOf
  by_cases h : q = src
  · subst h
    simp
  · have hne : (q == src) = false := by simpa using h
    simp only [List.lookup_cons, hne, h, ↓reduceIte, List.lookup_filter_bne_of_ne l h]

/-- Inserting IDs keeps every ID that a cache holds, at its time or later. -/
private theorem holds_foldl_insert (ids : List MessageId) (now : Nat) (x : SeenCache)
    {id : MessageId} {t : Nat} (h : x.Holds id t) :
    (ids.foldl (fun cache id => cache.insert now id) x).Holds id t :=
  foldl_inv ids (fun y : SeenCache => y.Holds id t) _
    (fun y i _ hy => Cache.holds_insert_mono y now i id hy) h

/-- Inserting IDs holds each of them at the time of the insertion. -/
private theorem holds_foldl_insert_mem (ids : List MessageId) (now : Nat) (x : SeenCache)
    {id : MessageId} (h : id ∈ ids) :
    (ids.foldl (fun cache id => cache.insert now id) x).Holds id now := by
  induction ids generalizing x with
  | nil => simp at h
  | cons i ids ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact holds_foldl_insert _ _ _ (Cache.holds_insert x now id)
    · exact ih _ h

/-- The IDONTWANTs keep every ID that a peer does not want, at its time or later. -/
private theorem receiveIDontWants_holds (c : ClientChoices) (now : Nat) (src : PeerId)
    (ds : List IDontWant) (x : RouterState) {q : PeerId} {id : MessageId} {t : Nat}
    (h : (dontSendOf x.dontSend q).Holds id t) :
    (dontSendOf (receiveIDontWants c now src ds x).dontSend q).Holds id t := by
  unfold receiveIDontWants
  dsimp only
  split
  · exact h
  · dsimp only
    rw [dontSendOf_cons]
    split
    · subst q
      exact holds_foldl_insert _ _ _ h
    · exact h

/-- The IDONTWANTs within the cap record each 20-byte ID they name, at the time of the RPC. -/
private theorem receiveIDontWants_record (c : ClientChoices) (now : Nat) (src : PeerId)
    (ds : List IDontWant) (x : RouterState) {d : IDontWant}
    (hd : d ∈ ds.take (c.maxIDontWantMessages - countOf x.counts.idontwants src))
    {b : ByteArray} (hb : b ∈ d.messageIds) {id : MessageId}
    (hid : MessageId.ofBytes? b = some id) :
    (dontSendOf (receiveIDontWants c now src ds x).dontSend src).Holds id now := by
  unfold receiveIDontWants
  dsimp only
  split
  · rename_i h
    rw [h] at hd
    simp at hd
  · dsimp only
    simp only [dontSendOf_cons, ↓reduceIte]
    exact holds_foldl_insert_mem _ _ _
      (List.mem_filterMap.2 ⟨b, List.mem_flatMap.2 ⟨d, hd, hb⟩, hid⟩)

/-- The GRAFTs keep the IDs that peers do not want. -/
private theorem graft_dontSend (p : GossipsubParameters) (pruneBackoffS : UInt64)
    (backoffMs now : Nat) (src : PeerId) (negative : Bool)
    (a : RouterState × RouterOutput) (l : List Graft) :
    (l.foldl (receiveGraft p pruneBackoffS backoffMs now src negative) a).1.dontSend =
      a.1.dontSend :=
  foldl_inv l (fun b : RouterState × RouterOutput => b.1.dontSend = a.1.dontSend) _
    (fun ⟨s, o⟩ g _ h => by
    rcases graft_cases p pruneBackoffS backoffMs now src negative s o g with
      ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;>
      simpa [e] using h) rfl

/-- The PRUNEs keep the IDs that peers do not want. -/
private theorem prune_dontSend (pruneBackoffMs now : Nat) (src : PeerId) (s : RouterState)
    (e : List (PeerId × ScoreEvent)) (l : List Prune) :
    (l.foldl (receivePrune pruneBackoffMs now src) (s, e)).1.dontSend = s.dontSend :=
  foldl_inv l (fun a : RouterState × List (PeerId × ScoreEvent) => a.1.dontSend = s.dontSend) _
    (fun r q _ h => by
    unfold receivePrune
    dsimp only
    split <;> exact h) rfl

/-- The IHAVEs and IWANTs keep the count of IDONTWANTs. -/
private theorem tail_idontwants (p : GossipsubParameters) (c : ClientChoices) (now : Nat)
    (src : PeerId) (s3 : RouterState) (ctrl : Control) (k : GossipCounts) (o : RouterOutput) :
    (ctrl.iwant.foldl (receiveIWant c src s3)
      (ctrl.ihave.foldl (receiveIHave p c now src s3) (k, o))).1.idontwants = k.idontwants := by
  have h1 : (ctrl.ihave.foldl (receiveIHave p c now src s3) (k, o)).1.idontwants =
      k.idontwants :=
    foldl_inv ctrl.ihave (fun b : GossipCounts × RouterOutput => b.1.idontwants = k.idontwants) _
      (fun ⟨k', o'⟩ h _ hk => by
        unfold receiveIHave
        dsimp only
        split
        · exact hk
        · split
          · exact hk
          · split <;> exact hk) rfl
  refine foldl_inv ctrl.iwant
    (fun b : GossipCounts × RouterOutput => b.1.idontwants = k.idontwants) _
    (fun ⟨k', o'⟩ w _ hk => ?_) h1
  unfold receiveIWant
  refine foldl_inv _ (fun b : GossipCounts × RouterOutput => b.1.idontwants = k.idontwants) _
    (fun ⟨k'', o''⟩ id _ hk' => ?_) hk
  unfold answerId
  dsimp only
  split
  · exact hk'
  · split
    · exact hk'
    · exact hk'

/-- The state of an RPC that the graylist does not drop, before its IDONTWANTs.

It keeps the IDs that peers do not want, and the counts of IDONTWANTs. -/
private theorem receiveRpc_idontwant_eq
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit)) :
    ∃ x : RouterState, x.dontSend = s.dontSend ∧ x.counts.idontwants = s.counts.idontwants ∧
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1 =
        receiveIDontWants c now src rpc.control.idontwant x := by
  obtain ⟨pt, pp, s1, a1, a2, s3, t, -, -, rfl, ha1, ha2, hs3, ht, e, -⟩ :=
    receiveRpc_eq_raw p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp }
    rpc.publish
  rw [← ha1] at e1
  refine ⟨{ s3 with
    counts := t.1
    peerExtensions := (receiveExtensions src rpc.control.extensions s.peerExtensions).1 },
    ?_, ?_, ?_⟩
  · show s3.dontSend = s.dontSend
    rw [hs3, prune_dontSend, ha2, graft_dontSend, e1]
  · show t.1.idontwants = s.counts.idontwants
    have hc3 : s3.counts = s.counts := by rw [hs3, prune_counts, ha2, graft_counts, e1]
    rw [ht]
    split
    · exact congrArg GossipCounts.idontwants hc3
    · rw [tail_idontwants, hc3]
  · rw [e]
    unfold receiveIDontWants
    dsimp only
    split <;> rfl

/-- An RPC keeps every ID that a peer does not want, at its time or later. -/
theorem receiveRpc_dontSend {q : PeerId} {id : MessageId} {t : Nat}
    (h : (dontSendOf s.dontSend q).Holds id t) :
    (dontSendOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.dontSend
        q).Holds id t := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hn.1 hn.2]
    exact h
  · obtain ⟨x, hx, -, e⟩ := receiveRpc_idontwant_eq p c backoffMs pruneBackoffMs standing msgId
      validate now src rpc s hn
    rw [e]
    exact receiveIDontWants_holds c now src _ x (hx ▸ h)

/-- An RPC records each 20-byte ID that an IDONTWANT within the cap names, for its sender. -/
theorem receiveRpc_dontSend_record
    -- The router reads the RPC: its sender is not graylisted, or it is explicit.
    (hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- The IDONTWANT `d` is among the first ones of the RPC that the cap per heartbeat allows.
    {d : IDontWant} (hd : d ∈ rpc.control.idontwant.take
      (c.maxIDontWantMessages - countOf s.counts.idontwants src))
    -- It names the bytes `b`.
    {b : ByteArray} (hb : b ∈ d.messageIds)
    -- They are the 20 bytes of the ID `id`.
    {id : MessageId} (hid : MessageId.ofBytes? b = some id) :
    -- After the RPC, the IDs the sender does not want hold `id`, at the time of the RPC or later.
    (dontSendOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.dontSend
        src).Holds id now := by
  obtain ⟨x, -, hk, e⟩ := receiveRpc_idontwant_eq p c backoffMs pruneBackoffMs standing msgId
    validate now src rpc s hn
  rw [e]
  exact receiveIDontWants_record c now src _ x (hk ▸ hd) hb hid

/-- An RPC relays no message to a peer that does not want its ID.

This holds while the latest IDONTWANT of the peer for the ID is younger than the seen lifetime. -/
theorem receiveRpc_skip_dontSend {q : PeerId} {id : MessageId} {t₀ : Nat}
    (he : (dontSendOf s.dontSend q).Holds id t₀) (ht : now < t₀ + p.seen_ttl * 1000)
    {m : Message} (hid : msgId m = id) :
    (q, m) ∉
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward
    := by
  intro h
  rw [receiveRpc_forward_delivered] at h
  obtain ⟨m', -, hm'⟩ := List.mem_flatMap.1 h
  obtain ⟨q', hq', e⟩ := List.mem_map.1 hm'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have hr := (List.mem_filter.1 hq').2
  simp only [relaysTo, hid, Cache.contains_of_holds _ he ht, Bool.not_true, Bool.and_false] at hr
  exact Bool.noConfusion hr

/-- An RPC never forwards a message back to the peer that sent it. -/
theorem receiveRpc_forward_ne_src {q : PeerId} {m : Message}
    (h : (q, m) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.forward) :
    q ≠ src := by
  rw [receiveRpc_forward_delivered] at h
  obtain ⟨m', -, hm'⟩ := List.mem_flatMap.1 h
  obtain ⟨q', hq', e⟩ := List.mem_map.1 hm'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have hr := (List.mem_filter.1 hq').2
  intro hq
  simp [hq] at hr

end IDontWant

section Events

variable (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
  (standing : PeerId → Standing) (msgId : Message → MessageId)
  (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState)

/-- The events that a step adds to a list are each about one peer. -/
private def About (src : PeerId) (old new : List (PeerId × ScoreEvent)) : Prop :=
  ∃ l, new = old ++ l ∧ ∀ e ∈ l, e.1 = src

private theorem About.refl (l : List (PeerId × ScoreEvent)) : About src l l :=
  ⟨[], by simp, by simp⟩

private theorem About.trans {a b d : List (PeerId × ScoreEvent)} (h1 : About src a b)
    (h2 : About src b d) : About src a d := by
  obtain ⟨l1, rfl, h1⟩ := h1
  obtain ⟨l2, rfl, h2⟩ := h2
  refine ⟨l1 ++ l2, by simp, fun e he => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact h1 e he
  · exact h2 e he

/-- A message adds only events about its sender. -/
private theorem message_events (a : RouterState × RouterOutput) (m : Message) :
    About src a.2.events (receiveMessage p c msgId validate now src a m).2.events := by
  obtain ⟨s, o⟩ := a
  unfold receiveMessage
  dsimp only
  split
  · refine ⟨_, rfl, fun e he => ?_⟩
    split at he <;> simp_all
  · split <;> exact ⟨_, rfl, by simp⟩

/-- A GRAFT adds only events about its sender. -/
private theorem graft_events (a : RouterState × RouterOutput) (g : Graft) :
    About src a.2.events
      (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative a g).2.events := by
  obtain ⟨s, o⟩ := a
  rcases graft_cases p c.pruneBackoffS backoffMs now src (standing src).negative s o g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;> rw [e]
  · exact About.refl src _
  · refine ⟨_, rfl, fun e he => ?_⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · split at he <;> simp_all
  · exact About.refl src _
  · exact ⟨_, rfl, by simp⟩
  · exact About.refl src _

/-- A PRUNE adds only events about its sender. -/
private theorem prune_events (a : RouterState × List (PeerId × ScoreEvent)) (q : Prune) :
    About src a.2 (receivePrune pruneBackoffMs now src a q).2 := by
  obtain ⟨s, l⟩ := a
  unfold receivePrune
  dsimp only
  split
  · exact About.refl src _
  · refine ⟨_, rfl, fun e he => ?_⟩
    split at he <;> simp_all

/-- The extensions of an RPC name only a late Extensions of its sender. -/
private theorem receiveExtensions_events (ext : Option ControlExtensions)
    (known : List (PeerId × Option ControlExtensions)) :
    ∀ e ∈ (receiveExtensions src ext known).2, e = (src, .extensionsAfterFirst) := by
  unfold receiveExtensions
  split
  · simp
  · split <;> simp

/-- The partial message of an RPC names only unrequested data of its sender. -/
private theorem partialEvents_events (a : Bool) (x : Option PartialMessagesExtension) :
    ∀ e ∈ partialEvents c a src x, e = (src, .unrequestedPartial) := by
  unfold partialEvents
  split
  · split <;> simp
  · simp

/-- An IHAVE or an IWANT adds no event. -/
private theorem tail_events (cond : Prop) [Decidable cond] (o : RouterOutput) (s3 : RouterState)
    (ctrl : Control) :
    (if cond then (s3.counts, o) else ctrl.iwant.foldl (receiveIWant c src s3)
      (ctrl.ihave.foldl (receiveIHave p c now src s3) (s3.counts, o))).2.events = o.events := by
  split
  · rfl
  · have h1 : (ctrl.ihave.foldl (receiveIHave p c now src s3) (s3.counts, o)).2.events =
        o.events := by
      refine foldl_inv ctrl.ihave
        (fun a : GossipCounts × RouterOutput => a.2.events = o.events) _ ?_ rfl
      rintro ⟨k, o'⟩ h _ e
      unfold receiveIHave
      dsimp only
      split
      · exact e
      · split
        · exact e
        · split <;> exact e
    refine foldl_inv ctrl.iwant
      (fun a : GossipCounts × RouterOutput => a.2.events = o.events) _ ?_ h1
    rintro a w _ e
    unfold receiveIWant
    refine foldl_inv _ (fun a : GossipCounts × RouterOutput => a.2.events = o.events) _ ?_ e
    rintro ⟨k, o'⟩ id _ e'
    unfold answerId
    dsimp only
    split
    · exact e'
    · split <;> exact e'

/-- Every event that an RPC names is about the peer that sent it. -/
theorem receiveRpc_events_src :
    ∀ e ∈ (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events,
      e.1 = src := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    simp
  · obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, -, ha1, ha2, -, htl, -, hr2⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    have h1 : About src [] a1.2.events := by
      rw [ha1]
      exact foldl_inv _ (fun a : RouterState × RouterOutput => About src [] a.2.events) _
        (fun a m _ h => h.trans src (message_events p c msgId validate now src a m))
        (About.refl src [])
    have h2 : About src [] a2.2.events := by
      rw [ha2]
      exact foldl_inv _ (fun a : RouterState × RouterOutput => About src [] a.2.events) _
        (fun a g _ h => h.trans src (graft_events p c backoffMs standing now src a g)) h1
    have h3 : About src [] (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src)
        (a2.1, [])).2 :=
      foldl_inv _ (fun a : RouterState × List (PeerId × ScoreEvent) => About src [] a.2) _
        (fun a q _ h => h.trans src (prune_events pruneBackoffMs now src a q))
        (About.refl src [])
    have h4 : tl.2.events = a2.2.events := by
      rw [htl]
      exact tail_events p c now src _ _ _ _
    obtain ⟨l2, e2, f2⟩ := h2
    obtain ⟨l3, e3, f3⟩ := h3
    rw [hr2]
    intro e he
    simp only [h4, e2, e3, List.nil_append, List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact f2 e he
    · exact f3 e he
    · rw [receiveExtensions_events src _ _ e he]
    · rw [partialEvents_events c src _ _ e he]

/-- A GRAFT for a joined topic within the backoff of its sender names it for a penalty.

The GRAFT is in the list, after other GRAFTs that keep the backoff, and the events only grow. -/
private theorem graft_fold_penalty {g : Graft} (l : List Graft) (hg : g ∈ l)
    (acc : RouterState × RouterOutput) (hx : src ∉ acc.1.explicit) (ht : g.topicId ∈ acc.1.topics)
    (hb : now < backoffEnd acc.1.backoff g.topicId src) :
    (src, .graftInBackoff g.topicId) ∈
      (l.foldl (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative)
        acc).2.events := by
  induction l generalizing acc with
  | nil => simp at hg
  | cons x l ih =>
    obtain ⟨s, o⟩ := acc
    simp only [List.foldl]
    rcases List.mem_cons.mp hg with rfl | hg
    · have hin : (src, ScoreEvent.graftInBackoff g.topicId) ∈
          (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative (s, o)
            g).2.events := by
        rcases graft_cases p c.pruneBackoffS backoffMs now src (standing src).negative s o g with
          ⟨h1, -⟩ | ⟨_, _, _, e⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩
        · exact absurd h1 hx
        · simp [e]
        · rcases h2 with h2 | h2
          · exact absurd ht h2
          · exact absurd hb h2.1
        · exact absurd hb h3
        · exact absurd hb h3
      obtain ⟨l', e, -⟩ := foldl_inv l (fun a : RouterState × RouterOutput =>
          About src
            (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative
              (s, o) g).2.events
            a.2.events) _
        (fun a g' _ h => h.trans src (graft_events p c backoffMs standing now src a g'))
        (About.refl src _)
      rw [e]
      exact List.mem_append_left _ hin
    · apply ih hg
      · obtain ⟨-, f2, -⟩ :=
          graft_fields p c.pruneBackoffS backoffMs now src (standing src).negative s o x
        rw [f2]; exact hx
      · obtain ⟨f1, -⟩ :=
          graft_fields p c.pruneBackoffS backoffMs now src (standing src).negative s o x
        rw [f1]; exact ht
      · exact Nat.lt_of_lt_of_le hb
          (graft_backoff_mono p c.pruneBackoffS backoffMs now src (standing src).negative s o x _)

/-- A GRAFT for a joined topic within the backoff of its sender names a behaviour penalty.

This needs a sender that is neither explicit nor graylisted. -/
theorem receiveRpc_graft_penalty {g : Graft} (hg : g ∈ rpc.control.graft)
    (hl : (standing src).belowGraylist = false) (hx : src ∉ s.explicit)
    (ht : g.topicId ∈ s.topics) (hb : now < backoffEnd s.backoff g.topicId src) :
    (src, .graftInBackoff g.topicId) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events := by
  have hn : ¬ ((standing src).belowGraylist = true ∧ src ∉ s.explicit) := by simp [hl]
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, -, htl, -, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  subst hs1
  obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp }
    rpc.publish
  rw [← ha1] at e1
  have G := graft_fold_penalty p c backoffMs standing now src rpc.control.graft hg a1
    (by rw [e1]; exact hx) (by rw [e1]; exact ht) (by rw [e1]; exact hb)
  rw [← ha2] at G
  have h4 : tl.2.events = a2.2.events := by
    rw [htl]
    exact tail_events p c now src _ _ _ _
  rw [hr2]
  simp only [h4]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ G))

/-- The mesh changes from one map to another that a list of events names, peer by peer. -/
private def Tracks (m0 m : List (String × List PeerId)) (ev : List (PeerId × ScoreEvent)) :
    Prop :=
  (∀ t q, q ∈ peersOf m t → q ∈ peersOf m0 t ∨ (q, .graft t) ∈ ev) ∧
    (∀ t q, q ∈ peersOf m0 t → q ∈ peersOf m t ∨ (q, .prune t) ∈ ev)

private theorem Tracks.refl (m : List (String × List PeerId)) (ev : List (PeerId × ScoreEvent)) :
    Tracks m m ev :=
  ⟨fun _ _ h => Or.inl h, fun _ _ h => Or.inl h⟩

private theorem Tracks.trans {m0 m1 m2 : List (String × List PeerId)}
    {ev1 ev2 : List (PeerId × ScoreEvent)} (h1 : Tracks m0 m1 ev1) (h2 : Tracks m1 m2 ev2)
    (hsub : ∀ x ∈ ev1, x ∈ ev2) : Tracks m0 m2 ev2 := by
  refine ⟨fun t q hq => ?_, fun t q hq => ?_⟩
  · rcases h2.1 t q hq with h | h
    · rcases h1.1 t q h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub _ h')
    · exact Or.inr h
  · rcases h1.2 t q hq with h | h
    · exact h2.2 t q h
    · exact Or.inr (hsub _ h)

private theorem Tracks.mono {m0 m : List (String × List PeerId)}
    {ev ev' : List (PeerId × ScoreEvent)} (h : Tracks m0 m ev) (hsub : ∀ x ∈ ev, x ∈ ev') :
    Tracks m0 m ev' :=
  ⟨fun t q hq => (h.1 t q hq).imp_right (hsub _), fun t q hq => (h.2 t q hq).imp_right (hsub _)⟩

private theorem About.sub {a b : List (PeerId × ScoreEvent)} (h : About src a b) :
    ∀ x ∈ a, x ∈ b := by
  obtain ⟨l, rfl, -⟩ := h
  exact fun x hx => List.mem_append_left _ hx

/-- A GRAFT names each change that it makes to a mesh. -/
private theorem graft_tracks (a : RouterState × RouterOutput) (g : Graft) :
    Tracks a.1.mesh
      (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative a g).1.mesh
      (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative a g).2.events := by
  obtain ⟨s, o⟩ := a
  rcases graft_cases p c.pruneBackoffS backoffMs now src (standing src).negative s o g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;> rw [e]
  · exact Tracks.refl _ _
  · refine ⟨fun t q hq => ?_, fun t q hq => ?_⟩
    · simp only [peersOf_setPeers] at hq
      split at hq
      · subst_vars; exact Or.inl (List.mem_filter.1 hq).1
      · exact Or.inl hq
    · simp only [peersOf_setPeers]
      split
      · rename_i ht
        subst ht
        by_cases hs : q = src
        · subst hs
          exact Or.inr (by simp [hq])
        · exact Or.inl (List.mem_filter.2 ⟨hq, by simpa using hs⟩)
      · exact Or.inl hq
  · exact Tracks.refl _ _
  · refine ⟨fun t q hq => ?_, fun t q hq => ?_⟩
    · simp only [peersOf_setPeers] at hq
      split at hq
      · rename_i ht
        subst ht
        rcases List.mem_append.1 hq with h | h
        · exact Or.inl h
        · simp only [List.mem_singleton] at h
          subst h
          exact Or.inr (by simp)
      · exact Or.inl hq
    · simp only [peersOf_setPeers]
      split
      · rename_i ht
        subst ht
        exact Or.inl (List.mem_append_left _ hq)
      · exact Or.inl hq
  · exact Tracks.refl _ _

/-- A PRUNE names each change that it makes to a mesh. -/
private theorem prune_tracks (a : RouterState × List (PeerId × ScoreEvent)) (q : Prune) :
    Tracks a.1.mesh (receivePrune pruneBackoffMs now src a q).1.mesh
      (receivePrune pruneBackoffMs now src a q).2 := by
  obtain ⟨s, l⟩ := a
  unfold receivePrune
  dsimp only
  split
  · exact Tracks.refl _ _
  · refine ⟨fun t x hx => ?_, fun t x hx => ?_⟩
    · simp only [peersOf_setPeers] at hx
      split at hx
      · subst_vars; exact Or.inl (List.mem_filter.1 hx).1
      · exact Or.inl hx
    · simp only [peersOf_setPeers]
      split
      · rename_i ht
        subst ht
        by_cases hs : x = src
        · subst hs
          exact Or.inr (by simp [hx])
        · exact Or.inl (List.mem_filter.2 ⟨hx, by simpa using hs⟩)
      · exact Or.inl hx

/-- An RPC names each change that it makes to a mesh. -/
private theorem receiveRpc_tracks :
    Tracks s.mesh
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    exact Tracks.refl _ _
  · obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, hs3, htl, hr1, hr2⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    subst hs1
    obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
      { s with peerTopics := pt, peerPartial := pp } rpc.publish
    rw [← ha1] at e1
    have h2 : Tracks s.mesh a2.1.mesh a2.2.events := by
      rw [ha2]
      refine foldl_inv _ (fun a : RouterState × RouterOutput => Tracks s.mesh a.1.mesh a.2.events) _
        (fun a g _ h => h.trans (graft_tracks p c backoffMs standing now src a g)
          (About.sub src (graft_events p c backoffMs standing now src a g))) ?_
      rw [e1]
      exact Tracks.refl _ _
    have h3 : Tracks a2.1.mesh s3.mesh
        (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (a2.1, [])).2 := by
      rw [hs3]
      exact foldl_inv _ (fun a : RouterState × List (PeerId × ScoreEvent) =>
          Tracks a2.1.mesh a.1.mesh a.2) _
        (fun a q _ h => h.trans (prune_tracks pruneBackoffMs now src a q)
          (About.sub src (prune_events pruneBackoffMs now src a q))) (Tracks.refl _ [])
    have h4 : tl.2.events = a2.2.events := by
      rw [htl]
      exact tail_events p c now src _ _ _ _
    rw [hr1, hr2]
    simp only [h4]
    exact (h2.mono fun x hx =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))).trans
      (h3.mono fun x hx =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) fun x hx => hx

/-- A peer that an RPC adds to a mesh is named as arriving there, for the score. -/
theorem receiveRpc_graft_event {t : String} {q : PeerId} (hold : q ∉ peersOf s.mesh t)
    (hnew : q ∈ peersOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh t) :
    (q, .graft t) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events :=
  ((receiveRpc_tracks p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1 t q
    hnew).resolve_left hold

/-- A peer that an RPC removes from a mesh is named as leaving it, for the score. -/
theorem receiveRpc_prune_event {t : String} {q : PeerId} (hold : q ∈ peersOf s.mesh t)
    (hnew : q ∉ peersOf
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.mesh t) :
    (q, .prune t) ∈
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events :=
  ((receiveRpc_tracks p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2 t q
    hold).resolve_left hnew

/-- A message names no arrival in a mesh. -/
private theorem message_no_graft (a : RouterState × RouterOutput) (m : Message)
    (h : ∀ q t, (q, ScoreEvent.graft t) ∉ a.2.events) (q : PeerId) (t : String) :
    (q, ScoreEvent.graft t) ∉ (receiveMessage p c msgId validate now src a m).2.events := by
  obtain ⟨s, o⟩ := a
  unfold receiveMessage
  dsimp only
  split
  · split <;> simp [h]
  · split <;> simp [h]

/-- A GRAFT from a peer with a negative score names no arrival in a mesh. -/
private theorem graft_no_graft (hn : (standing src).negative = true)
    (a : RouterState × RouterOutput) (g : Graft) (h : ∀ q t, (q, ScoreEvent.graft t) ∉ a.2.events)
    (q : PeerId) (t : String) :
    (q, ScoreEvent.graft t) ∉
      (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative a g).2.events := by
  obtain ⟨s, o⟩ := a
  rcases graft_cases p c.pruneBackoffS backoffMs now src (standing src).negative s o g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, hf, _, _⟩ | ⟨_, _, _, _, _, e⟩
  · rw [e]; exact h q t
  · rw [e]
    split <;> simp [h]
  · rw [e]; exact h q t
  · simp [hn] at hf
  · rw [e]; exact h q t

/-- A PRUNE names no arrival in a mesh. -/
private theorem prune_no_graft (a : RouterState × List (PeerId × ScoreEvent)) (r : Prune)
    (h : ∀ q t, (q, ScoreEvent.graft t) ∉ a.2) (q : PeerId) (t : String) :
    (q, ScoreEvent.graft t) ∉ (receivePrune pruneBackoffMs now src a r).2 := by
  obtain ⟨s, l⟩ := a
  unfold receivePrune
  dsimp only
  split
  · exact h q t
  · split <;> simp [h]

/-- An RPC from a peer with a negative score names no arrival in a mesh, for the score. -/
theorem receiveRpc_graft_negative_event (hn : (standing src).negative = true) (q : PeerId)
    (t : String) :
    (q, ScoreEvent.graft t) ∉
      (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events := by
  by_cases hg : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hg.1
      hg.2]
    simp
  · obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, -, ha1, ha2, -, htl, -, hr2⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hg
    have h1 : ∀ q t, (q, ScoreEvent.graft t) ∉ a1.2.events := by
      rw [ha1]
      exact foldl_inv _ (fun a : RouterState × RouterOutput =>
          ∀ q t, (q, ScoreEvent.graft t) ∉ a.2.events) _
        (fun a m _ h => message_no_graft p c msgId validate now src a m h) (by simp)
    have h2 : ∀ q t, (q, ScoreEvent.graft t) ∉ a2.2.events := by
      rw [ha2]
      exact foldl_inv _ (fun a : RouterState × RouterOutput =>
          ∀ q t, (q, ScoreEvent.graft t) ∉ a.2.events) _
        (fun a g _ h => graft_no_graft p c backoffMs standing now src hn a g h) h1
    have h3 : ∀ q t, (q, ScoreEvent.graft t) ∉
        (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (a2.1, [])).2 :=
      foldl_inv _ (fun a : RouterState × List (PeerId × ScoreEvent) =>
          ∀ q t, (q, ScoreEvent.graft t) ∉ a.2) _
        (fun a r _ h => prune_no_graft pruneBackoffMs now src a r h) (by simp)
    have h4 : tl.2.events = a2.2.events := by
      rw [htl]
      exact tail_events p c now src _ _ _ _
    rw [hr2]
    simp only [h4, List.mem_append, not_or]
    exact ⟨⟨⟨h2 q t, h3 q t⟩, fun h => by simpa using receiveExtensions_events src _ _ _ h⟩,
      fun h => by simpa using partialEvents_events c src _ _ _ h⟩

/-- The GRAFTs of a list never decline their sender in silence on a joined topic.

Suppose each peer of the mesh is in a given list, or is the sender with its arrival named.

After a GRAFT of the topic, the sender is in that list, its arrival is named, or it has a PRUNE. -/
private theorem graft_fold_answered (t : String) (m0 : List PeerId) (l : List Graft)
    -- `acc` is the state and the output before the fold.
    (acc : RouterState × RouterOutput)
    -- The topic is joined.
    (ht : t ∈ acc.1.topics)
    -- Each peer of the mesh of the topic is in the list, or is the sender with its arrival named.
    (hm : ∀ x ∈ peersOf acc.1.mesh t,
      x ∈ m0 ∨ (x = src ∧ (src, ScoreEvent.graft t) ∈ acc.2.events))
    -- A GRAFT of the list is for the topic, or the sender is already answered.
    (hp : (∃ g ∈ l, g.topicId = t) ∨ src ∈ m0 ∨ (src, ScoreEvent.graft t) ∈ acc.2.events ∨
      ∃ b, (src, pruneOf t b) ∈ acc.2.control) :
    -- After the fold, the sender is in the list, its arrival is named, or it has a PRUNE.
    src ∈ m0 ∨
      (src, ScoreEvent.graft t) ∈
        (l.foldl (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative)
          acc).2.events ∨
      ∃ b, (src, pruneOf t b) ∈
        (l.foldl (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative)
          acc).2.control := by
  induction l generalizing acc with
  | nil =>
    rcases hp with ⟨g, hg, -⟩ | hp
    · simp at hg
    · exact hp
  | cons g l ih =>
    obtain ⟨s, o⟩ := acc
    simp only [List.foldl]
    -- The step keeps the events and the control messages before it, and the topics.
    have hev : ∀ e ∈ o.events, e ∈
        (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative (s, o)
          g).2.events := by
      obtain ⟨l', e', -⟩ := graft_events p c backoffMs standing now src (s, o) g
      intro e he
      rw [e']
      exact List.mem_append_left _ he
    have hct := fun x (hx : x ∈ o.control) =>
      graft_control_mono p c.pruneBackoffS backoffMs now src (standing src).negative s o g hx
    obtain ⟨f1, -⟩ := graft_fields p c.pruneBackoffS backoffMs now src (standing src).negative s o g
    refine ih _ (by rw [f1]; exact ht) (fun x hx => ?_) ?_
    -- The hypothesis on the mesh of the topic holds after the step.
    · rcases graft_step_mesh p c.pruneBackoffS backoffMs now src (standing src).negative s o g t x
        hx with h | ⟨hxs, -⟩
      · rcases hm x h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, hev _ h2⟩
      · by_cases hin : x ∈ peersOf s.mesh t
        · rcases hm x hin with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, hev _ h2⟩
        · rw [hxs] at hin hx ⊢
          exact Or.inr ⟨rfl,
            ((graft_tracks p c backoffMs standing now src (s, o) g).1 t src hx).resolve_left hin⟩
    -- The GRAFT of the topic, if it is this one, leaves its answer; an answer before stays.
    · by_cases hg : g.topicId = t
      · subst hg
        right
        rcases graft_cases p c.pruneBackoffS backoffMs now src (standing src).negative s o g with
          ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, h3, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩
        · exact Or.inr (Or.inr ⟨0, by rw [e]; simp⟩)
        · exact Or.inr (Or.inr ⟨remainingSeconds now
            (backoffEnd s.backoff g.topicId src + backoffMs), by rw [e]; simp⟩)
        · rcases h3 with h3 | ⟨-, h3⟩
          · exact absurd ht h3
          · rcases hm _ h3 with h | ⟨-, h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl (hev _ h))
        · exact Or.inr (Or.inl (by rw [e]; simp))
        · exact Or.inr (Or.inr ⟨c.pruneBackoffS, by rw [e]; simp⟩)
      · rcases hp with ⟨g', hg', hgt⟩ | h | h | ⟨b, h⟩
        · rcases List.mem_cons.1 hg' with rfl | hg'
          · exact absurd hgt hg
          · exact Or.inl ⟨g', hg', hgt⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (hev _ h)))
        · exact Or.inr (Or.inr (Or.inr ⟨b, hct _ h⟩))

/-- A GRAFT for a joined topic, in an RPC that the graylist keeps, is never declined in silence.

Its sender was in the mesh, or joins it with its arrival named, or gets a PRUNE. -/
theorem receiveRpc_graft_answered {g : Graft}
    -- The GRAFT `g` is one of the RPC.
    (hg : g ∈ rpc.control.graft)
    -- The graylist does not drop the RPC.
    (hn : ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- The topic of the GRAFT is joined.
    (ht : g.topicId ∈ s.topics) :
    -- The sender was in the mesh, or joins it and the RPC names its arrival, or gets a PRUNE.
    src ∈ peersOf s.mesh g.topicId ∨
      (src, ScoreEvent.graft g.topicId) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events ∨
      ∃ b, (src, pruneOf g.topicId b) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.control
    := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, -, htl, -, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  subst hs1
  obtain ⟨⟨se, mc, e1, -⟩, -⟩ := message_fold p c now src msgId validate
    { s with peerTopics := pt, peerPartial := pp }
    rpc.publish
  rw [← ha1] at e1
  have G := graft_fold_answered p c backoffMs standing now src g.topicId
    (peersOf s.mesh g.topicId) rpc.control.graft a1 (by rw [e1]; exact ht)
    (fun x hx => Or.inl (by rw [e1] at hx; exact hx)) (Or.inl ⟨g, hg, rfl⟩)
  rw [← ha2] at G
  obtain ⟨-, -, T3, -⟩ := tail_props p c now src _ a2.2 s3 rpc.control tl htl
  have h4 : tl.2.events = a2.2.events := by
    rw [htl]
    exact tail_events p c now src _ _ _ _
  rw [hr2]
  rcases G with h | h | ⟨b, h⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    simp only [h4, List.append_assoc]
    exact List.mem_append_left _ h
  · exact Or.inr (Or.inr ⟨b, T3 _ h⟩)

/-- A message names its first delivery when its ID is new, and seen IDs come from such names. -/
private theorem message_firstDelivery (a : RouterState × RouterOutput) (m : Message) :
    -- A message on a joined topic, with an ID not in the seen cache, names its first delivery.
    (m.topic ∈ a.1.topics → a.1.seen.contains now (p.seen_ttl * 1000) (msgId m) = false →
      (src, .firstDelivery m.topic (msgId m) (validate m)) ∈
        (receiveMessage p c msgId validate now src a m).2.events) ∧
    -- The topics stay.
    (receiveMessage p c msgId validate now src a m).1.topics = a.1.topics ∧
    -- A seen ID was seen before `m`, or is the ID of `m`, whose first delivery is named.
    ∀ id, (receiveMessage p c msgId validate now src a m).1.seen.contains now
        (p.seen_ttl * 1000) id = true →
      a.1.seen.contains now (p.seen_ttl * 1000) id = true ∨
        (id = msgId m ∧ (src, .firstDelivery m.topic (msgId m) (validate m)) ∈
          (receiveMessage p c msgId validate now src a m).2.events) := by
  obtain ⟨s, o⟩ := a
  unfold receiveMessage
  dsimp only
  split
  · rename_i h
    exact ⟨fun ht hc => by simp_all, rfl, fun id h => Or.inl h⟩
  · rename_i h
    split <;>
    · refine ⟨fun _ _ => by simp, rfl, fun id hid => ?_⟩
      rcases (Cache.contains_insert_eq _ _ _ _ _ _).1 hid with h' | ⟨rfl, -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨rfl, by simp⟩

/-- The fold of the messages names the first delivery of each new ID on a joined topic.

The name may come from an earlier message of the list with the same ID. -/
private theorem message_fold_firstDelivery (l : List Message) (a : RouterState × RouterOutput)
    {m : Message} (hm : m ∈ l) (ht : m.topic ∈ a.1.topics)
    (hc : a.1.seen.contains now (p.seen_ttl * 1000) (msgId m) = false) :
    ∃ m' ∈ l, msgId m' = msgId m ∧ (src, .firstDelivery m'.topic (msgId m) (validate m')) ∈
      (l.foldl (receiveMessage p c msgId validate now src) a).2.events := by
  have keep : ∀ (l' : List Message) (b : RouterState × RouterOutput) x, x ∈ b.2.events →
      x ∈ (l'.foldl (receiveMessage p c msgId validate now src) b).2.events := by
    intro l' b x hx
    exact About.sub src (foldl_inv l'
      (fun a' : RouterState × RouterOutput => About src b.2.events a'.2.events) _
      (fun a' m' _ h => h.trans src (message_events p c msgId validate now src a' m'))
      (About.refl src _)) x hx
  induction l generalizing a with
  | nil => simp at hm
  | cons x l ih =>
    simp only [List.foldl]
    obtain ⟨F1, F2, F3⟩ := message_firstDelivery p c msgId validate now src a x
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨m, List.mem_cons_self, rfl, keep _ _ _ (F1 ht hc)⟩
    · cases hc' : (receiveMessage p c msgId validate now src a x).1.seen.contains now
          (p.seen_ttl * 1000) (msgId m) with
      | false =>
        obtain ⟨m', hm', e, hin⟩ := ih _ hm (by rw [F2]; exact ht) hc'
        exact ⟨m', List.mem_cons_of_mem _ hm', e, hin⟩
      | true =>
        rcases F3 _ hc' with h | ⟨e, hin⟩
        · rw [hc] at h; exact absurd h Bool.false_ne_true
        · refine ⟨x, List.mem_cons_self, e.symm, ?_⟩
          rw [e]
          exact keep _ _ _ hin

/-- An RPC names the first delivery of each message of it on a joined topic whose ID is new.

The name carries the topic and the validation of the first message of the RPC with that ID.

This needs a sender that the graylist does not drop. -/
theorem receiveRpc_firstDelivery_event {m : Message} (hm : m ∈ rpc.publish)
    (hn : ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit)) (ht : m.topic ∈ s.topics)
    (hc : s.seen.contains now (p.seen_ttl * 1000) (msgId m) = false) :
    ∃ m' ∈ rpc.publish, msgId m' = msgId m ∧
      (src, .firstDelivery m'.topic (msgId m) (validate m')) ∈
        (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
          s).2.events := by
  obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, hs1, ha1, ha2, -, htl, -, hr2⟩ :=
    receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
  subst hs1
  obtain ⟨m', hm', e, hin⟩ := message_fold_firstDelivery p c msgId validate now src rpc.publish
    ({ s with peerTopics := pt, peerPartial := pp }, {}) hm ht hc
  rw [← ha1] at hin
  have h2 : About src a1.2.events a2.2.events := by
    rw [ha2]
    exact foldl_inv _ (fun a : RouterState × RouterOutput => About src a1.2.events a.2.events) _
      (fun a g _ h => h.trans src (graft_events p c backoffMs standing now src a g))
      (About.refl src _)
  have h4 : tl.2.events = a2.2.events := by
    rw [htl]
    exact tail_events p c now src _ _ _ _
  refine ⟨m', hm', e, ?_⟩
  rw [hr2]
  simp only [h4]
  exact List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (About.sub src h2 _ hin)))

end Events

section Extensions

variable (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
  (standing : PeerId → Standing) (msgId : Message → MessageId)
  (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState)

/-- A list of events names no violation of v1.3 or of the partial message extension. -/
private def NoLate (l : List (PeerId × ScoreEvent)) : Prop :=
  ∀ e ∈ l, e.2 ≠ .extensionsAfterFirst ∧ e.2 ≠ .unrequestedPartial

/-- A message names no protocol violation. -/
private theorem message_no_late (a : RouterState × RouterOutput) (m : Message)
    (h : NoLate a.2.events) : NoLate (receiveMessage p c msgId validate now src a m).2.events := by
  obtain ⟨s, o⟩ := a
  unfold receiveMessage NoLate at *
  dsimp only
  split
  · split <;> simpa [or_imp, forall_and] using h
  · split <;> simpa [or_imp, forall_and] using h

/-- A GRAFT names no protocol violation. -/
private theorem graft_no_late (a : RouterState × RouterOutput) (g : Graft)
    (h : NoLate a.2.events) :
    NoLate (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative a g).2.events
    := by
  obtain ⟨s, o⟩ := a
  unfold NoLate at *
  rcases graft_cases p c.pruneBackoffS backoffMs now src (standing src).negative s o g with
    ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;> rw [e]
  · exact h
  · split <;> simpa [or_imp, forall_and] using h
  · exact h
  · simpa [or_imp, forall_and] using h
  · exact h

/-- A PRUNE names no protocol violation. -/
private theorem prune_no_late (a : RouterState × List (PeerId × ScoreEvent)) (r : Prune)
    (h : NoLate a.2) : NoLate (receivePrune pruneBackoffMs now src a r).2 := by
  obtain ⟨s, l⟩ := a
  unfold receivePrune NoLate at *
  dsimp only
  split
  · exact h
  · split <;> simpa [or_imp, forall_and] using h

/-- An RPC names one late Extensions exactly when it is one; then the event is about its sender.

The router reads the RPC, the first RPC of its sender came before, and the RPC carries extensions.

It names none otherwise, so a first RPC with extensions names none. -/
theorem receiveRpc_filter_extensionsAfterFirst :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events.filter
        (·.2 = .extensionsAfterFirst) =
      if ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit) ∧
          (s.peerExtensions.lookup src).isSome ∧ rpc.control.extensions.isSome
      then [(src, .extensionsAfterFirst)] else [] := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    simp [hn]
  · obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, -, ha1, ha2, -, htl, -, hr2⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    have h1 : NoLate a1.2.events := by
      rw [ha1]
      exact foldl_inv _ (fun a : RouterState × RouterOutput => NoLate a.2.events) _
        (fun a m _ h => message_no_late p c msgId validate now src a m h) (by simp [NoLate])
    have h2 : NoLate a2.2.events := by
      rw [ha2]
      exact foldl_inv _ (fun a : RouterState × RouterOutput => NoLate a.2.events) _
        (fun a g _ h => graft_no_late p c backoffMs standing now src a g h) h1
    have h3 : NoLate (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (a2.1, [])).2 :=
      foldl_inv _ (fun a : RouterState × List (PeerId × ScoreEvent) => NoLate a.2) _
        (fun a r _ h => prune_no_late pruneBackoffMs now src a r h) (by simp [NoLate])
    have h4 : tl.2.events = a2.2.events := by
      rw [htl]
      exact tail_events p c now src _ _ _ _
    rw [hr2]
    simp only [h4, List.filter_append]
    rw [List.filter_eq_nil_iff.2 fun e he => by simpa using (h2 e he).1,
      List.filter_eq_nil_iff.2 fun e he => by simpa using (h3 e he).1]
    rw [(List.filter_eq_nil_iff (l := partialEvents c _ src rpc.partialMessage)).2 fun e he => by
      rw [partialEvents_events c src _ _ e he]
      simp]
    unfold receiveExtensions
    split <;> rename_i hl <;> simp [hn, hl]

open Classical in
/-- The partial message of an RPC names unrequested data exactly when the extension says so. -/
private theorem partialEvents_eq (known : List (PeerId × Option ControlExtensions))
    (x : Option PartialMessagesExtension) :
    partialEvents c (advertisesPartial known src) src x =
      if (∃ e, known.lookup src = some (some e) ∧ e.partialMessages = true) ∧
          ∃ y, x = some y ∧ y.partialMessage.isSome = true ∧
            ∀ t, y.topic? = some t → t ∉ c.partialRequests ∧ t ∉ c.partialGrace
      then [(src, ScoreEvent.unrequestedPartial)] else [] := by
  unfold partialEvents advertisesPartial
  rcases known.lookup src with _ | _ | e <;> cases x <;> simp
  rename_i y
  rcases y.topic? with _ | t <;> by_cases hm : y.partialMessage.isSome = true <;> simp [hm]

open Classical in
/-- An RPC names unrequested partial data, once and about its sender, exactly when it should. -/
theorem receiveRpc_filter_unrequestedPartial :
    -- The events of unrequested partial message data that the RPC names.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).2.events.filter
        (·.2 = .unrequestedPartial) =
      -- The router reads the RPC: the sender is not graylisted, or it is explicit.
      if ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit) ∧
          -- The first RPC of the sender, this one or an earlier one, advertised the extension.
          (∃ e, (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
            s).1.peerExtensions.lookup src = some (some e) ∧ e.partialMessages = true) ∧
          -- The RPC carries partial message data.
          ∃ x, rpc.partialMessage = some x ∧ x.partialMessage.isSome = true ∧
            -- No request and no grace covers its topic, and a topic that is not UTF-8 has neither.
            ∀ t, x.topic? = some t → t ∉ c.partialRequests ∧ t ∉ c.partialGrace
      -- Then it names one such event, about its sender, and else none.
      then [(src, ScoreEvent.unrequestedPartial)] else [] := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    simp [hn]
  · obtain ⟨pt, pp, s1, a1, a2, s3, tl, _dn, _k, -, -, -, ha1, ha2, -, htl, hr1, hr2⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    have h1 : NoLate a1.2.events := by
      rw [ha1]
      exact foldl_inv _ (fun a : RouterState × RouterOutput => NoLate a.2.events) _
        (fun a m _ h => message_no_late p c msgId validate now src a m h) (by simp [NoLate])
    have h2 : NoLate a2.2.events := by
      rw [ha2]
      exact foldl_inv _ (fun a : RouterState × RouterOutput => NoLate a.2.events) _
        (fun a g _ h => graft_no_late p c backoffMs standing now src a g h) h1
    have h3 : NoLate (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (a2.1, [])).2 :=
      foldl_inv _ (fun a : RouterState × List (PeerId × ScoreEvent) => NoLate a.2) _
        (fun a r _ h => prune_no_late pruneBackoffMs now src a r h) (by simp [NoLate])
    have h4 : tl.2.events = a2.2.events := by
      rw [htl]
      exact tail_events p c now src _ _ _ _
    rw [hr2]
    simp only [h4, List.filter_append]
    rw [List.filter_eq_nil_iff.2 fun e he => by simpa using (h2 e he).2,
      List.filter_eq_nil_iff.2 fun e he => by simpa using (h3 e he).2,
      List.filter_eq_nil_iff.2 fun e he => by
        rw [receiveExtensions_events src _ _ e he]
        simp,
      List.filter_eq_self.2 fun e he => by
        rw [partialEvents_events c src _ _ e he]
        simp]
    rw [hr1, partialEvents_eq]
    simp [hn]

/-- The first RPC of a peer records the extensions that it carries.

They are none when the RPC carries no Extensions control message.

This holds whether the router reads the RPC or ignores it. -/
theorem receiveRpc_peerExtensions_first (hfirst : s.peerExtensions.lookup src = none) :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
      rpc s).1.peerExtensions.lookup src = some rpc.control.extensions := by
  rw [receiveRpc_peerExtensions_eq]
  simp [hfirst]

/-- After the first RPC of a peer, no RPC of it changes the recorded extensions of any peer.

This holds whatever the RPC carries, an Extensions control message or not. -/
theorem receiveRpc_peerExtensions_of_isSome_lookup (h : (s.peerExtensions.lookup src).isSome) :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src
      rpc s).1.peerExtensions = s.peerExtensions := by
  rw [receiveRpc_peerExtensions_eq]
  simp [h]

/-- The state after RPCs from one peer, each read in turn, and the events named.

The run fixes one time and one standing for all its RPCs, so no penalty in it graylists the peer. -/
def receiveRpcs : List Rpc → RouterState → RouterState × List (PeerId × ScoreEvent)
  | [], r => (r, [])
  | x :: xs, r =>
    let o := receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src x r
    let t := receiveRpcs xs o.1
    (t.1, o.2.events ++ t.2)

/-- An RPC names a late Extensions exactly when the filter of its events holds one. -/
private theorem mem_late_iff (l : List (PeerId × ScoreEvent)) :
    (src, .extensionsAfterFirst) ∈ l ↔
      (src, .extensionsAfterFirst) ∈ l.filter (·.2 = .extensionsAfterFirst) := by
  simp [List.mem_filter]

/-- Once a peer has a record, read RPCs name a late Extensions exactly when one carries some. -/
private theorem receiveRpcs_late (rpcs : List Rpc) :
    ∀ r : RouterState, (r.peerExtensions.lookup src).isSome →
      ¬((standing src).belowGraylist = true ∧ src ∉ r.explicit) →
      ((src, .extensionsAfterFirst) ∈
          (receiveRpcs p c backoffMs pruneBackoffMs standing msgId validate now src rpcs r).2 ↔
        ∃ x ∈ rpcs, x.control.extensions.isSome) := by
  induction rpcs with
  | nil => intro r _ _; simp [receiveRpcs]
  | cons x xs ih =>
    intro r hk hn
    have hk' := receiveRpc_peerExtensions_of_isSome_lookup p c backoffMs pruneBackoffMs standing
      msgId validate now src x r hk
    have hx := receiveRpc_explicit_eq p c backoffMs pruneBackoffMs standing msgId validate now src
      x r
    have hf := receiveRpc_filter_extensionsAfterFirst p c backoffMs pruneBackoffMs standing msgId
      validate now src x r
    simp only [receiveRpcs]
    rw [List.mem_append, ih _ (by rw [hk']; exact hk) (by rw [hx]; exact hn),
      mem_late_iff src (receiveRpc _ _ _ _ _ _ _ _ _ _ _).2.events, hf]
    by_cases he : x.control.extensions.isSome <;> simp [hn, hk, he]

/-- The router names a late Extensions along RPCs of one peer exactly when they break the order. -/
theorem receiveRpcs_extensionsAfterFirst (rpcs : List Rpc)
    -- The router reads every RPC of the peer: it is not graylisted, or it is explicit.
    (hn : ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit))
    -- The router has no extensions recorded for the peer at the start.
    (hfirst : s.peerExtensions.lookup src = none) :
    -- The events name a late Extensions of the peer.
    (src, .extensionsAfterFirst) ∈
        (receiveRpcs p c backoffMs pruneBackoffMs standing msgId validate now src rpcs s).2 ↔
      -- An RPC after the first one carries extensions.
      checkExtensionsOrder rpcs = false := by
  cases rpcs with
  | nil => simp [receiveRpcs, checkExtensionsOrder]
  | cons x xs =>
    have hk := receiveRpc_peerExtensions_first p c backoffMs pruneBackoffMs standing msgId validate
      now src x s hfirst
    have hx := receiveRpc_explicit_eq p c backoffMs pruneBackoffMs standing msgId validate now src
      x s
    have hf := receiveRpc_filter_extensionsAfterFirst p c backoffMs pruneBackoffMs standing msgId
      validate now src x s
    simp only [receiveRpcs]
    rw [List.mem_append, receiveRpcs_late p c backoffMs pruneBackoffMs standing msgId validate now
      src xs _ (by rw [hk]; rfl) (by rw [hx]; exact hn),
      mem_late_iff src (receiveRpc _ _ _ _ _ _ _ _ _ _ _).2.events, hf]
    simp [hfirst, checkExtensionsOrder, Option.isSome_iff_ne_none]

end Extensions

section Partial

variable (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
  (standing : PeerId → Standing) (msgId : Message → MessageId)
  (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState)

/-- After a subscription change, the entry of its peer and topic is what its flags say. -/
theorem applyPartial_lookup_self (m : List ((PeerId × String) × PartialMode)) (sub : SubOpts) :
    (applyPartial src m sub).lookup (src, sub.topicId) =
      if sub.asksPartial then some .requests
      else if sub.sendsPartial then some .sends else none := by
  unfold applyPartial SubOpts.partialMode
  cases sub.asksPartial <;> cases sub.sendsPartial <;>
    simp [List.lookup_filter_bne_self]

/-- An unsubscription leaves no entry for its peer and topic, whatever its flags. -/
theorem applyPartial_unsubscribe (m : List ((PeerId × String) × PartialMode)) {sub : SubOpts}
    (hs : sub.subscribe = false) :
    (applyPartial src m sub).lookup (src, sub.topicId) = none := by
  obtain ⟨ha, hd⟩ := Rpc.SubOpts.partial_of_unsubscribe hs
  simp [applyPartial_lookup_self, ha, hd]

/-- A subscription change keeps the entry of every other peer and topic. -/
theorem applyPartial_lookup_ne (m : List ((PeerId × String) × PartialMode)) (sub : SubOpts)
    {key : PeerId × String} (h : key ≠ (src, sub.topicId)) :
    (applyPartial src m sub).lookup key = m.lookup key := by
  have hb : (key == (src, sub.topicId)) = false := by simpa using h
  unfold applyPartial
  split
  · exact List.lookup_filter_bne_of_ne m h
  · simp [List.lookup, hb, List.lookup_filter_bne_of_ne m h]

/-- A peer whose first RPC did not advertise the extension gets no partial message or metadata. -/
theorem getsPartial_takesMetadata_of_not_advertised {q : PeerId}
    -- No first RPC of the peer yet, or one without the extension, whatever its subscription flags.
    (h : ∀ e, s.peerExtensions.lookup q = some (some e) → e.partialMessages = false) (t : String) :
    getsPartial c s q t = false ∧ takesMetadata c s q t = false := by
  unfold getsPartial takesMetadata partialOf advertisesPartial
  rcases hk : s.peerExtensions.lookup q with _ | _ | e
  · simp
  · simp
  · simp [h e hk]

/-- An RPC applies its subscription changes, in order, to what peers said of partial messages. -/
theorem receiveRpc_peerPartial :
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s).1.peerPartial =
      -- An RPC that the graylist drops changes nothing there.
      if (standing src).belowGraylist = true ∧ src ∉ s.explicit then s.peerPartial
      else rpc.subscriptions.foldl (applyPartial src) s.peerPartial := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    simp [hn]
  · simp only [hn, ↓reduceIte]
    exact (receiveRpc_partial_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s hn).1

/-- A peer advertised the extension exactly when its recorded first RPC names it. -/
theorem advertisesPartial_eq_true_iff (known : List (PeerId × Option ControlExtensions))
    (q : PeerId) :
    advertisesPartial known q = true ↔
      ∃ e, known.lookup q = some (some e) ∧ e.partialMessages = true := by
  unfold advertisesPartial
  rcases known.lookup q with _ | _ | e <;> simp

open Classical in
/-- An RPC delivers its partial message to the application, with its sender, when it should. -/
theorem receiveRpc_deliveredPartials :
    -- The partial messages that the RPC delivers to the application, each with its sender.
    (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s).2.deliveredPartials =
      -- The router reads the RPC: the sender is not graylisted, or it is explicit.
      if ¬((standing src).belowGraylist = true ∧ src ∉ s.explicit) ∧
          -- The first RPC of the sender, this one or an earlier one, advertised the extension.
          ∃ e, (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
            s).1.peerExtensions.lookup src = some (some e) ∧ e.partialMessages = true
      -- Then it delivers it, whatever the topic and whether the sender is in a mesh or not.
      then rpc.partialMessage.toList.map (src, ·) else [] := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2]
    simp [hn]
  · obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hr1, hr2⟩ :=
      receiveRpc_eq p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    rw [hr2, hr1]
    by_cases ha : advertisesPartial
        (receiveExtensions src rpc.control.extensions s.peerExtensions).1 src = true
    · simp [hn, ha, (advertisesPartial_eq_true_iff _ _).1 ha]
    · have hb := mt (advertisesPartial_eq_true_iff _ src).2 ha
      simp only [Bool.not_eq_true] at ha
      simp [hn, ha, hb]

/-- An RPC forwards no full message to a peer that gets partial messages on its topic. -/
theorem receiveRpc_forward_full {x : PeerId × Message}
    (hx : x ∈ (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s).2.forward) :
    getsPartial c s x.1 x.2.topic = false := by
  rw [receiveRpc_forward_delivered] at hx
  obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
  have h := (List.mem_filter.1 hq).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- Each peer that an RPC lists for partial messages gets them on that topic. -/
theorem receiveRpc_partialForward {x : PeerId × String}
    (hx : x ∈ (receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc
      s).2.partialForward) :
    getsPartial c s x.1 x.2 = true := by
  by_cases hn : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · rw [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn.1
      hn.2] at hx
    simp at hx
  · obtain ⟨-, P2⟩ :=
      receiveRpc_partial_facts p c backoffMs pruneBackoffMs standing msgId validate now src rpc s hn
    obtain ⟨hne, hg⟩ := P2 x hx
    rwa [getsPartial_foldl_ne c hne rpc.subscriptions s
      { s with peerPartial := rpc.subscriptions.foldl (applyPartial src) s.peerPartial } rfl rfl]
      at hg

/-- What a peer gets of a partial message of the application, when it gets something. -/
private theorem partialFor_eq_some {q : PeerId} {x y : PartialMessagesExtension}
    (h : partialFor c s q x = some y) :
    -- The topic is UTF-8, the peer may get parts metadata there, and it gets data only if it asked.
    ∃ t, x.topic? = some t ∧ takesMetadata c s q t = true ∧
      y = if getsPartial c s q t then x else { x with partialMessage := none } := by
  unfold partialFor at h
  split at h
  · exact absurd h (by simp)
  · rename_i t ht
    have hm : takesMetadata c s q t = true := by
      cases hm' : takesMetadata c s q t
      · simp [hm'] at h
      · rfl
    refine ⟨t, ht, hm, ?_⟩
    by_cases hg : getsPartial c s q t = true
    · simp only [hg, hm, ↓reduceIte, Bool.true_and] at h ⊢
      split at h
      · exact (Option.some.inj h).symm
      · exact absurd h (by simp)
    · simp only [hg, hm, ↓reduceIte, Bool.true_and, Bool.false_eq_true] at h ⊢
      split at h
      · exact (Option.some.inj h).symm
      · exact absurd h (by simp)

/-- A partial message that the router sends comes from the application, to the same peer. -/
private theorem mem_sendPartials {msgs : List (PeerId × PartialMessagesExtension)} {q : PeerId}
    {y : PartialMessagesExtension} (hy : (q, y) ∈ (sendPartials c s msgs).partials) :
    ∃ x, (q, x) ∈ msgs ∧ partialFor c s q x = some y := by
  obtain ⟨⟨q', x⟩, hx, he⟩ := List.mem_filterMap.1 hy
  cases h : partialFor c s q' x with
  | none => simp [h] at he
  | some y' =>
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, hx, h⟩

/-- No partial message data goes to a peer that did not ask for partial messages on its topic. -/
theorem sendPartials_data {msgs : List (PeerId × PartialMessagesExtension)} {q : PeerId}
    {y : PartialMessagesExtension} (hy : (q, y) ∈ (sendPartials c s msgs).partials)
    (hd : y.partialMessage.isSome = true) :
    -- So a peer that can only send partial messages gets no data, as the extension requires.
    ∃ t, y.topic? = some t ∧ getsPartial c s q t = true := by
  obtain ⟨x, -, hx⟩ := mem_sendPartials c s hy
  obtain ⟨t, ht, -, rfl⟩ := partialFor_eq_some c s hx
  refine ⟨t, ?_, ?_⟩
  · split <;> exact ht
  · by_cases hg : getsPartial c s q t = true
    · exact hg
    · simp [hg] at hd

/-- Every partial message goes to a peer that may get parts metadata on its topic. -/
theorem sendPartials_metadata {msgs : List (PeerId × PartialMessagesExtension)} {q : PeerId}
    {y : PartialMessagesExtension} (hy : (q, y) ∈ (sendPartials c s msgs).partials) :
    -- That peer said that it can send partial messages there, and this node supports them there.
    ∃ t, y.topic? = some t ∧ takesMetadata c s q t = true := by
  obtain ⟨x, -, hx⟩ := mem_sendPartials c s hy
  obtain ⟨t, ht, hm, rfl⟩ := partialFor_eq_some c s hx
  exact ⟨t, by split <;> exact ht, hm⟩

/-- A peer that gets partial messages on a topic may also get parts metadata there. -/
private theorem takesMetadata_of_getsPartial {q : PeerId} {t : String}
    (h : getsPartial c s q t = true) :
    takesMetadata c s q t = true := by
  simp only [getsPartial, takesMetadata, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h ⊢
  exact ⟨h.1, by rw [h.2]; simp⟩

/-- A peer that asked for partial messages on the topic gets each nonempty message whole. -/
theorem sendPartials_requested {msgs : List (PeerId × PartialMessagesExtension)} {q : PeerId}
    {x : PartialMessagesExtension} {t : String} (hx : (q, x) ∈ msgs) (ht : x.topic? = some t)
    (hg : getsPartial c s q t = true)
    (hne : (x.partialMessage.isSome || x.partsMetadata.isSome) = true) :
    (q, x) ∈ (sendPartials c s msgs).partials := by
  refine List.mem_filterMap.2 ⟨(q, x), hx, ?_⟩
  simp [partialFor, ht, hg, takesMetadata_of_getsPartial c s hg, hne]

/-- A peer that can send partial messages on the topic, without asking, gets the metadata. -/
theorem sendPartials_sends {msgs : List (PeerId × PartialMessagesExtension)} {q : PeerId}
    {x : PartialMessagesExtension} {t : String} (hx : (q, x) ∈ msgs) (ht : x.topic? = some t)
    (hm : takesMetadata c s q t = true) (hg : getsPartial c s q t = false)
    (hmd : x.partsMetadata.isSome = true) :
    -- It gets each message that has metadata, without its data.
    (q, { x with partialMessage := none }) ∈ (sendPartials c s msgs).partials := by
  refine List.mem_filterMap.2 ⟨(q, x), hx, ?_⟩
  simp [partialFor, ht, hg, hm, hmd]

/-- A publish keeps what peers said of partial messages, and their extensions. -/
private theorem publishPeers_partial (sel : Select) (topic : String) :
    (publishPeers p c sel standing now topic s).1.peerPartial = s.peerPartial ∧
    (publishPeers p c sel standing now topic s).1.peerExtensions = s.peerExtensions := by
  unfold publishPeers
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- Every partial message that the application publishes names its topic and group. -/
theorem publishPartial_partials
    -- The selector of the fanout.
    (sel : Select)
    -- The topic and the group of the partial message.
    (topic : String) (group : ByteArray)
    -- The encoded parts and the parts metadata of each peer, each optional, and one peer.
    (parts : PeerId → Option ByteArray × Option ByteArray) {q : PeerId}
    -- A partial message.
    {y : PartialMessagesExtension}
    -- The router sends the peer that partial message.
    (hy : (q, y) ∈ (publishPartial p c sel standing now topic group parts s).2.partials) :
    -- It names the topic.
    y.topicId = topic.toUTF8 ∧
      -- It names the group.
      y.groupId = group ∧
      -- It goes to a peer that may get parts metadata on the topic.
      takesMetadata c s q topic = true ∧
      -- It carries data only to a peer that asked for partial messages on the topic.
      (y.partialMessage.isSome = true → getsPartial c s q topic = true) := by
  obtain ⟨h1, h2⟩ := publishPeers_partial p c standing now s sel topic
  unfold publishPartial at hy
  generalize publishPeers p c sel standing now topic s = r at hy h1 h2
  obtain ⟨s', peers⟩ := r
  dsimp only at hy h1 h2
  have hg : getsPartial c s' q = getsPartial c s q := getsPartial_congr c q h1 (by rw [h2])
  have hm : takesMetadata c s' q = takesMetadata c s q := takesMetadata_congr c q h1 (by rw [h2])
  obtain ⟨x, hx, hp⟩ := mem_sendPartials c s' hy
  obtain ⟨q', -, he⟩ := List.mem_map.1 hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨t, ht, htm, rfl⟩ := partialFor_eq_some c s' hp
  simp only [PartialMessagesExtension.topic?, String.toUTF8_eq_toByteArray,
    EthLib.Base.fromUTF8?_toByteArray, Option.some.injEq] at ht
  subst ht
  rw [← hg, ← hm]
  refine ⟨by split <;> rfl, by split <;> rfl, htm, fun hd => ?_⟩
  split at hd
  · assumption
  · simp at hd

private def emitPartial (t : String) (g : ByteArray) (data : PeerId → Bool)
    (f : PeerId → Option ByteArray × Option ByteArray)
    (q : PeerId) : Option (PeerId × PartialMessagesExtension) :=
  let d := if data q then (f q).1 else none
  if d.isSome || (f q).2.isSome then
    some (q, { topicId := t.toUTF8, groupId := g, partialMessage := d, partsMetadata := (f q).2 })
  else none

private theorem filterMap_cons_eq_append {α β : Type} (x : α) (l : List α) (f : α → Option β) :
    (x :: l).filterMap f = (f x).toList ++ l.filterMap f := by
  rw [List.filterMap_cons]
  cases f x <;> rfl

private theorem sendPartials_eq_filterMap (c : ClientChoices) (s : RouterState) (qs : List PeerId)
    (t : String) (g : ByteArray) (f : PeerId → Option ByteArray × Option ByteArray) :
    (sendPartials c s (qs.map fun q =>
      (q, { topicId := t.toUTF8, groupId := g,
            partialMessage := (f q).1, partsMetadata := (f q).2 }))).partials =
      (qs.filter fun q => takesMetadata c s q t).filterMap
        (emitPartial t g (fun q => getsPartial c s q t) f) := by
  have point (q : PeerId) :
      (partialFor c s q
        { topicId := t.toUTF8, groupId := g,
          partialMessage := (f q).1, partsMetadata := (f q).2 }).map (q, ·) =
        if takesMetadata c s q t then emitPartial t g (fun q => getsPartial c s q t) f q
        else none := by
    unfold partialFor
    dsimp only [PartialMessagesExtension.topic?]
    rw [String.toUTF8_eq_toByteArray, EthLib.Base.fromUTF8?_toByteArray]
    dsimp only
    cases hm : takesMetadata c s q t <;> cases hd : getsPartial c s q t <;>
      simp [emitPartial, hd]
  unfold sendPartials
  dsimp only
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, filterMap_cons_eq_append, List.filter_cons]
    dsimp only
    rw [point q, ih]
    cases h : takesMetadata c s q t <;> simp only [Bool.false_eq_true,
      ↓reduceIte, filterMap_cons_eq_append, Option.toList_none, List.nil_append]

private def isEitherPeer (x y q : PeerId) : Bool := q == x || q == y

private theorem eq_of_filter_isEitherPeer (l r : List PeerId)
    (h : ∀ x y, l.filter (isEitherPeer x y) = r.filter (isEitherPeer x y)) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons y r => simpa [List.filter_cons, isEitherPeer] using h y y
  | cons x l ih =>
    cases r with
    | nil => simpa [List.filter_cons, isEitherPeer] using h x x
    | cons y r =>
      have fst := h x y
      simp [isEitherPeer] at fst
      have eq : x = y := fst.1
      subst y
      congr 1
      apply ih
      intro a b
      specialize h a b
      cases he : isEitherPeer a b x <;> simpa [List.filter_cons, he] using h

private theorem observe_pair_filter (l : List PeerId) (t : String) (g : ByteArray)
    (d : PeerId → Bool) (f : PeerId → Option ByteArray × Option ByteArray) (x y : PeerId)
    (mx : (f x).2 ≠ none) (my : (f y).2 ≠ none) :
    ((l.filterMap (emitPartial t g d f)).map Prod.fst).filter (isEitherPeer x y) =
      l.filter (isEitherPeer x y) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases he : isEitherPeer x y q = true
    · have m : (f q).2 ≠ none := by
        simp [isEitherPeer] at he
        rcases he with rfl | rfl <;> assumption
      have ms : (f q).2.isSome = true := by
        cases h : (f q).2
        · exact absurd h m
        · rfl
      simp only [filterMap_cons_eq_append, emitPartial, ms, Bool.or_true, ↓reduceIte,
        Option.toList_some, List.cons_append, List.nil_append, List.map_cons, List.filter_cons, he]
      rw [ih]
    · rw [filterMap_cons_eq_append]
      cases hh : emitPartial t g d f q with
      | none => simp [he, ih]
      | some z =>
        unfold emitPartial at hh
        dsimp only at hh
        split at hh <;> split at hh <;> try contradiction
        all_goals
          obtain rfl := Option.some.inj hh
          simp [he, ih]

private theorem detect_data_flag (l : List PeerId) (t : String) (g : ByteArray)
    (d : PeerId → Bool) (f : PeerId → Option ByteArray × Option ByteArray) (q : PeerId)
    (hasData : (f q).1 ≠ none) :
    (∃ z ∈ l.filterMap (emitPartial t g d f), z.1 = q ∧ z.2.partialMessage ≠ none) ↔
      q ∈ l ∧ d q = true := by
  constructor
  · rintro ⟨z, hz, rfl, pos⟩
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hz
    unfold emitPartial at he
    dsimp only at he
    split at he <;> split at he <;> try contradiction
    · obtain rfl := Option.some.inj he
      exact ⟨ha, by assumption⟩
    · obtain rfl := Option.some.inj he
      exact absurd rfl pos
  · rintro ⟨mem, flag⟩
    have hs : (f q).1.isSome = true := by
      cases hh : (f q).1
      · exact absurd hh hasData
      · rfl
    refine ⟨(q,
      { topicId := t.toUTF8, groupId := g,
        partialMessage := (f q).1, partsMetadata := (f q).2 }),
      List.mem_filterMap.mpr ⟨q, mem, by simp [emitPartial, flag, hs]⟩, rfl, hasData⟩

private theorem filterMap_emitPartial_eq_of_tests (l r : List PeerId) (d e : PeerId → Bool)
    (t : String) (g : ByteArray) (tests : List (PeerId → Option ByteArray × Option ByteArray))
    -- Every pair of peers has a test giving both metadata.
    (metadata : ∀ x y, ∃ f ∈ tests, (f x).2 ≠ none ∧ (f y).2 ≠ none)
    -- Every peer has a test giving it data.
    (data : ∀ q, ∃ f ∈ tests, (f q).1 ≠ none)
    -- Both lists emit the same partials on every test.
    (agree : ∀ f ∈ tests, l.filterMap (emitPartial t g d f) = r.filterMap (emitPartial t g e f))
    (f : PeerId → Option ByteArray × Option ByteArray) :
    -- Both lists emit the same partials on every assignment.
    l.filterMap (emitPartial t g d f) = r.filterMap (emitPartial t g e f) := by
  have eq : l = r := by
    apply eq_of_filter_isEitherPeer
    intro x y
    obtain ⟨u, hu, mx, my⟩ := metadata x y
    rw [← observe_pair_filter l t g d u x y mx my, ← observe_pair_filter r t g e u x y mx my,
      agree u hu]
  subst r
  have flags (q) (hq : q ∈ l) : d q = e q := by
    obtain ⟨u, hu, hasData⟩ := data q
    have hd := detect_data_flag l t g d u q hasData
    rw [agree u hu, detect_data_flag l t g e u q hasData] at hd
    cases dd : d q <;> cases ee : e q
    · rfl
    · have := hd.mp ⟨hq, ee⟩
      rw [dd] at this
      exact absurd this.2 (by decide)
    · have := hd.mpr ⟨hq, dd⟩
      rw [ee] at this
      exact absurd this.2 (by decide)
    · rfl
  clear agree
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [filterMap_cons_eq_append, filterMap_cons_eq_append, ih (fun q m => flags q (.tail _ m))]
    simp [emitPartial, flags x (.head _)]

private def samplePartialState (t : String) (ps : List PeerId) (m : PartialMode) : RouterState :=
  { explicit := ps
    peerExtensions := ps.map fun q => (q, some { partialMessages := true })
    peerPartial := ps.map fun q => ((q, t), m) }

private def enablePartialTopic (c : ClientChoices) (t : String) : ClientChoices :=
  { c with floodPublish := true, partialSupports := [t] }

private theorem publishPartial_sample (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (st : PeerId → Standing) (now : Nat) (t : String) (g : ByteArray)
    (ps : List PeerId) (m : PartialMode)
    (f : PeerId → Option ByteArray × Option ByteArray) (hn : m ≠ .neither) :
    (publishPartial p (enablePartialTopic c t) sel st now t g f
      (samplePartialState t ps m)).2.partials =
      ps.filterMap (emitPartial t g (fun _ => m == .requests) f) := by
  have hs : publishPeers p (enablePartialTopic c t) sel st now t (samplePartialState t ps m) =
      (samplePartialState t ps m, []) := rfl
  unfold publishPartial
  rw [hs]
  dsimp only
  rw [sendPartials_eq_filterMap]
  have mode (q) (h : q ∈ ps) : partialOf (samplePartialState t ps m) q t = m := by
    clear hs
    unfold partialOf advertisesPartial
    have a : (samplePartialState t ps m).peerExtensions.lookup q =
        some (some { partialMessages := true }) := by
      induction ps with
      | nil => contradiction
      | cons x xs ih =>
        change ((x, _) :: (samplePartialState t xs m).peerExtensions).lookup q = _
        by_cases e : q = x
        · subst x; simp
        · rw [List.lookup, ih ((List.mem_cons.mp h).resolve_left e)]
          cases q == x <;> rfl
    have b : (samplePartialState t ps m).peerPartial.lookup (q, t) = some m := by
      clear a
      induction ps with
      | nil => contradiction
      | cons x xs ih =>
        change (((x, t), m) :: (samplePartialState t xs m).peerPartial).lookup (q, t) = _
        by_cases e : q = x
        · subst x; simp
        · rw [List.lookup, ih ((List.mem_cons.mp h).resolve_left e)]
          cases (q, t) == (x, t) <;> rfl
    rw [a, b]
  have sup : (enablePartialTopic c t).supportsPartial t = true := by
    unfold ClientChoices.supportsPartial
    simp [enablePartialTopic]
  have active : ∀ q ∈ ps, takesMetadata (enablePartialTopic c t) (samplePartialState t ps m) q t =
      true := fun q h => by simp [takesMetadata, sup, mode q h, hn]
  change ((ps.filter _).filterMap _) = _
  rw [List.filter_eq_self.mpr active]
  generalize samplePartialState t ps m = s at mode ⊢
  clear active hs
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    rw [filterMap_cons_eq_append, filterMap_cons_eq_append, ih fun x hx => mode x (.tail _ hx)]
    simp [emitPartial, getsPartial, sup, mode q (.head _)]

/-- Tests distinguish partial publishers iff every pair gets metadata and each peer gets data. -/
theorem publishPartial_tests_complete_iff (p : GossipsubParameters) (sel : Select)
    (st : PeerId → Standing) (now : Nat) (t : String) (g : ByteArray)
    (tests : List (PeerId → Option ByteArray × Option ByteArray)) :
    -- Agreement on the test suite forces agreement on every partial assignment.
    (∀ (c : ClientChoices) (s r : RouterState),
      (∀ f ∈ tests, (publishPartial p c sel st now t g f s).2.partials =
        (publishPartial p c sel st now t g f r).2.partials) →
      ∀ f, (publishPartial p c sel st now t g f s).2.partials =
        (publishPartial p c sel st now t g f r).2.partials) ↔
    -- Every pair of peers receives metadata together in some test.
    (∀ x y, ∃ f ∈ tests, (f x).2 ≠ none ∧ (f y).2 ≠ none) ∧
    -- Every peer receives partial data in some test.
    (∀ x, ∃ f ∈ tests, (f x).1 ≠ none) := by
  constructor
  · intro all
    let base : ClientChoices :=
      { dScore := 0, dOut := 0, gossipFactor := (0, 1), gossipRoundUp := false,
        floodPublish := true, pruneBackoffS := 1, unsubscribeBackoffS := 1,
        maxIHaveMessages := 0, maxIHaveLength := 0, gossipRetransmission := 0,
        maxIDontWantMessages := 0 }
    have cmp (l r : List PeerId) (m n : PartialMode)
        (hm : m ≠ .neither) (hn : n ≠ .neither)
        (h : ∀ f ∈ tests,
          l.filterMap (emitPartial t g (fun _ => m == .requests) f) =
          r.filterMap (emitPartial t g (fun _ => n == .requests) f))
        (u : PeerId → Option ByteArray × Option ByteArray) :
        l.filterMap (emitPartial t g (fun _ => m == .requests) u) =
        r.filterMap (emitPartial t g (fun _ => n == .requests) u) := by
      rw [← publishPartial_sample p base sel st now t g l m u hm,
        ← publishPartial_sample p base sel st now t g r n u hn]
      apply all
      intro f hf
      rw [publishPartial_sample _ _ _ _ _ _ _ _ _ _ hm,
        publishPartial_sample _ _ _ _ _ _ _ _ _ _ hn]
      exact h f hf
    constructor
    · intro x y
      apply Classical.byContradiction
      intro h
      have miss (f) (hf : f ∈ tests) : (f x).2 = none ∨ (f y).2 = none := by
        by_cases e : (f x).2 = none
        · exact .inl e
        · exact .inr (Classical.byContradiction fun e' => h ⟨_, hf, e, e'⟩)
      by_cases xy : x = y
      · subst y
        have bad := cmp [x] [] .sends .sends (by decide) (by decide) (by
          intro f hf
          have m := (miss f hf).elim id id
          simp [emitPartial, m]) (fun _ => (none, some .empty))
        simp [emitPartial] at bad
      · have bad := cmp [x, y] [y, x] .sends .sends (by decide) (by decide) (by
          intro f hf
          rcases miss f hf with m | m <;> simp [filterMap_cons_eq_append, emitPartial, m])
          (fun _ => (none, some .empty))
        simp [emitPartial, xy] at bad
    · intro x
      apply Classical.byContradiction
      intro h
      have bad := cmp [x] [x] .sends .requests (by decide) (by decide) (by
        intro f hf
        have m : (f x).1 = none := Classical.byContradiction fun e => h ⟨_, hf, e⟩
        simp [filterMap_cons_eq_append, emitPartial, m]) (fun _ => (some .empty, none))
      simp [emitPartial] at bad
  · rintro ⟨m, d⟩ c s r agree f
    have reduce (state : RouterState) :
        ∃ (l : List PeerId) (data : PeerId → Bool), ∀ u,
          (publishPartial p c sel st now t g u state).2.partials =
            l.filterMap (emitPartial t g data u) := by
      unfold publishPartial
      exact ⟨_, _, fun u => sendPartials_eq_filterMap _ _ _ _ _ u⟩
    obtain ⟨l, a, hl⟩ := reduce s
    obtain ⟨u, b, hu⟩ := reduce r
    rw [hl, hu]
    apply filterMap_emitPartial_eq_of_tests l u a b t g tests m d _ f
    intro w hw
    rw [← hl, ← hu]
    exact agree w hw

end Partial

end EthLib.Networking.Proofs.Gossip.Router
