module

public import EthLib.Networking.Proofs.Gossip.Heartbeat
import Batteries.Data.List.Lemmas

/-!
# Proofs: when the gossipsub heartbeat stops changing the meshes

Two heartbeats in a row, with the same peer scores, leave each joined mesh within `D_high` peers.

This needs that no backoff held before the first one ends between them.

A heartbeat keeps each joined mesh exactly when each is so bounded and has no deficit to fill.

This is the mesh maintenance of gossipsub v1.1, without its opportunistic grafting.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Heartbeat

open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Router

/-- No mesh of a joined topic has a deficit that a graftable peer of the topic outside it can fill.

A mesh with such a peer outside it holds at least `D_low` peers.

If that peer is outbound, the mesh also holds at least `D_out` outbound peers. -/
def MeshDeficitsExhausted (p : GossipsubParameters) (c : ClientChoices)
    (standing : PeerId → Standing) (s : RouterState) (now : Nat) : Prop :=
  ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t, graftable standing now s t q = true →
    q ∉ peersOf s.mesh t →
      p.D_low ≤ (peersOf s.mesh t).length ∧
        (q ∈ s.outbound → c.dOut ≤ ((peersOf s.mesh t).filter (· ∈ s.outbound)).length)

/-- Each mesh of a joined topic holds no peer twice, no negative peer and at most `D_high` peers. -/
def MeshesBounded (p : GossipsubParameters) (standing : PeerId → Standing)
    (r : RouterState) : Prop :=
  ∀ t ∈ r.topics, (peersOf r.mesh t).Nodup ∧
    (∀ q ∈ peersOf r.mesh t, (standing q).negative = false) ∧
    (peersOf r.mesh t).length ≤ p.D_high

variable {p : GossipsubParameters} {c : ClientChoices} {sel : Select} {rank : Rank}
  {standing : PeerId → Standing} {now : Nat} {s : RouterState} {t : String}
  {m : List PeerId} {q : PeerId}

/-- A lawful choice that leaves out a peer of its pool takes as many peers as asked. -/
private theorem length_sel_of_not_mem (hsel : sel.Lawful) {n : Nat} (hmem : q ∈ m)
    (hmissed : q ∉ sel n m) : (sel n m).length = n := by
  obtain ⟨hsub, hsize⟩ := hsel n m
  have hsmall : (sel n m).length < m.length := by
    apply Nat.lt_of_not_ge
    intro h
    exact hmissed ((hsub.eq_of_length_le h).symm ▸ hmem)
  omega

/-- A lawful choice from a pool with no member is empty. -/
private theorem sel_eq_nil (hsel : sel.Lawful) (n : Nat) (l : List PeerId)
    (hempty : ∀ q ∈ l, False) : sel n l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun q h => hempty q ((hsel n l).1.subset h)

/-- A mesh with no repeated peer and no negative peer is its own non-negative part. -/
private theorem nonNegativeMesh_eq (hnodup : (peersOf s.mesh t).Nodup)
    (hpositive : ∀ q ∈ peersOf s.mesh t, (standing q).negative = false) :
    nonNegativeMesh standing s t = peersOf s.mesh t := by
  have hsub : (peersOf s.mesh t).eraseDups.Sublist (peersOf s.mesh t) :=
    List.eraseDupsBy_sublist (r := (· == ·))
  have hlength := hnodup.length_le_of_subset
    (l₂ := (peersOf s.mesh t).eraseDups) (fun _ h => List.mem_eraseDups.mpr h)
  rw [nonNegativeMesh, hsub.eq_of_length_le hlength]
  exact List.filter_eq_self.mpr fun q hq => by simp [hpositive q hq]

/-- A peer of a topic that a heartbeat may GRAFT there. -/
private def Eligible (standing : PeerId → Standing) (now : Nat) (s : RouterState)
    (t : String) (q : PeerId) : Prop :=
  q ∈ topicPeers s t ∧ graftable standing now s t q = true

/-- The GRAFT candidates outside a list are the eligible peers outside it. -/
private theorem mem_graftCandidates_iff :
    q ∈ graftCandidates standing now s t m ↔ Eligible standing now s t q ∧ q ∉ m := by
  rw [mem_graftCandidates, Eligible, and_assoc]

/-- No allowed peer outside a mesh can fill its low deficit or its outbound deficit. -/
private def Ready (p : GossipsubParameters) (c : ClientChoices) (out : List PeerId)
    (allowed : PeerId → Prop) (m : List PeerId) : Prop :=
  ∀ q, allowed q → q ∉ m →
    p.D_low ≤ m.length ∧ (q ∈ out → c.dOut ≤ (m.filter (· ∈ out)).length)

/-- Deficits are exhausted exactly when no eligible peer can fill a mesh of a joined topic. -/
private theorem meshDeficitsExhausted_iff :
    MeshDeficitsExhausted p c standing s now ↔
      ∀ t ∈ s.topics, Ready p c s.outbound (Eligible standing now s t) (peersOf s.mesh t) :=
  ⟨fun h t ht q hq habsent => h t ht q hq.1 hq.2 habsent,
    fun h t ht q hq hlive habsent => h t ht q ⟨hq, hlive⟩ habsent⟩

/-- Pruning `D` or more distinct peers keeps `D` of them.

When it keeps fewer than `D_out` outbound peers, it keeps every outbound one. -/
private theorem keepPeers_spec (hsel : sel.Lawful) (hc : c.dOut ≤ p.D) (hnodup : m.Nodup)
    (hlarge : p.D ≤ m.length) (order : Rank) (out : List PeerId) :
    (keepPeers p c sel order out m).length = p.D ∧
      (((keepPeers p c sel order out m).filter (· ∈ out)).length < c.dOut →
        m.filter (· ∈ out) ⊆ keepPeers p c sel order out m) := by
  have hlength := keepPeers_length p c sel order hsel out m hnodup
  have hsub := (keepPeers_le p c sel order hsel out m).2
  have hout := keepPeers_outbound p c sel order hsel out m hnodup hc hlarge
  refine ⟨by omega, fun hshort q hq =>
    Classical.byContradiction fun hmissing => ?_⟩
  -- Without `q`, the kept outbound peers are distinct outbound peers of the mesh other than `q`.
  have hle := List.Nodup.length_le_of_subset
    ((keepPeers_nodup p c sel order hsel out m hnodup).filter (· ∈ out))
    (l₂ := (m.filter (· ∈ out)).erase q) fun x hx => by
      have hne : x ≠ q := fun h => hmissing (h ▸ (List.mem_filter.mp hx).1)
      exact (List.mem_erase_of_ne hne).mpr
        (List.mem_filter.mpr ⟨hsub x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩)
  rw [List.length_erase_of_mem hq] at hle
  have hpos := List.length_pos_of_mem hq
  omega

/-- Pruning a mesh keeps it without a deficit that an allowed peer can fill. -/
private theorem ready_keepPeers {allowed : PeerId → Prop} {out : List PeerId}
    (hDlow : p.D_low ≤ p.D) (hc : c.dOut ≤ p.D) (hsel : sel.Lawful) (order : Rank)
    (hnodup : m.Nodup) (hlarge : p.D ≤ m.length) (hready : Ready p c out allowed m) :
    Ready p c out allowed (keepPeers p c sel order out m) := by
  obtain ⟨hsize, hincl⟩ := keepPeers_spec hsel hc hnodup hlarge order out
  intro q hallowed hmissing
  refine ⟨hsize.symm ▸ hDlow, fun hq => Nat.le_of_not_gt fun hshort => ?_⟩
  have habsent : q ∉ m := fun hmem =>
    hmissing (hincl hshort (List.mem_filter.mpr ⟨hmem, decide_eq_true hq⟩))
  have hcount := (hready q hallowed habsent).2 hq
  refine Nat.not_le.mpr hshort (Nat.le_trans hcount
    (List.Nodup.length_le_of_subset (hnodup.filter _) ?_))
  exact fun _ h => List.mem_filter.mpr ⟨hincl hshort h, (List.mem_filter.mp h).2⟩

/-- After the low and high bound steps, an eligible peer left out sees `D_low` peers. -/
private theorem fill_low_le
    -- The low bound is at most the target, the target at most the high bound.
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    -- The outbound count is at most the target.
    (hc : c.dOut ≤ p.D)
    -- The choice is lawful and the starting mesh holds no peer twice.
    (hsel : sel.Lawful) (order : Rank) (hnodup : m.Nodup)
    -- The peer `q` is eligible.
    (heligible : Eligible standing now s t q) :
    -- If `q` is outside the mesh after the two steps, that mesh holds at least `D_low` peers.
    let filled := if m.length < p.D_low then
        m ++ sel (p.D - m.length) (graftCandidates standing now s t m)
      else m
    let pruned := if p.D_high < filled.length then keepPeers p c sel order s.outbound filled
      else filled
    q ∉ pruned → p.D_low ≤ pruned.length := by
  dsimp only
  by_cases hneed : m.length < p.D_low
  · rw [ite_eq_left hneed]
    let pool := graftCandidates standing now s t m
    let count := p.D - m.length
    have hupto : (m ++ sel count pool).length ≤ p.D_high := by
      rw [List.length_append, (hsel _ _).2]
      unfold count
      omega
    rw [ite_eq_right (Nat.not_lt.mpr hupto)]
    intro hmissing
    have horig : q ∉ m := fun h => hmissing (List.mem_append_left _ h)
    have hleft : q ∉ sel count pool := fun h => hmissing (List.mem_append_right _ h)
    have hexact := length_sel_of_not_mem hsel (mem_graftCandidates_iff.mpr ⟨heligible, horig⟩) hleft
    rw [List.length_append, hexact]
    unfold count
    omega
  · rw [ite_eq_right hneed]
    intro _
    split
    next hover =>
      have hlarge : p.D ≤ m.length := by omega
      rw [(keepPeers_spec hsel hc hnodup hlarge order s.outbound).1]
      exact hDlow
    next => omega

/-- After the outbound quota step, no eligible peer left out can fill a deficit. -/
private theorem ready_quota (hsel : sel.Lawful) (m : List PeerId)
    (henough : ∀ q, Eligible standing now s t q → q ∉ m → p.D_low ≤ m.length) :
    let n := (m.filter (· ∈ s.outbound)).length
    let next := if p.D_low ≤ m.length ∧ n < c.dOut then
        m ++ sel (c.dOut - n) ((graftCandidates standing now s t m).filter (· ∈ s.outbound))
      else m
    Ready p c s.outbound (Eligible standing now s t) next := by
  intro n next q heligible hmissing
  by_cases hneed : p.D_low ≤ m.length ∧ n < c.dOut
  · let pool := (graftCandidates standing now s t m).filter (· ∈ s.outbound)
    let chosen := sel (c.dOut - n) pool
    have hadded : next = m ++ chosen := ite_eq_left hneed
    rw [hadded, List.mem_append, not_or] at hmissing
    rw [hadded, List.length_append]
    refine ⟨Nat.le_trans hneed.1 (Nat.le_add_right _ _), fun h => ?_⟩
    have havailable : q ∈ pool :=
      List.mem_filter.mpr ⟨mem_graftCandidates_iff.mpr ⟨heligible, hmissing.1⟩, decide_eq_true h⟩
    have htaken : chosen.length = c.dOut - n := length_sel_of_not_mem hsel havailable hmissing.2
    have honly : chosen.filter (· ∈ s.outbound) = chosen :=
      List.filter_eq_self.mpr fun a ha =>
        (List.mem_filter.mp ((hsel _ _).1.subset ha)).2
    rw [List.filter_append, honly, List.length_append, htaken]
    change c.dOut ≤ n + (c.dOut - n)
    omega
  · have hsame : next = m := ite_eq_right hneed
    rw [hsame] at hmissing ⊢
    have hlower := henough q heligible hmissing
    exact ⟨hlower, fun _ => Nat.le_of_not_gt fun hless => hneed ⟨hlower, hless⟩⟩

/-- After one heartbeat, no eligible peer outside a maintained mesh can fill a deficit. -/
private theorem meshAfter_ready (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    (hc : c.dOut ≤ p.D) (hsel : sel.Lawful) :
    Ready p c s.outbound (Eligible standing now s t) (meshAfter p c sel rank standing now s t) := by
  have hnodup : (nonNegativeMesh standing s t).Nodup :=
    List.nodup_eraseDups.filter _
  unfold meshAfter
  exact ready_quota hsel _ fun _ heligible => fill_low_le hDlow hD hc hsel rank hnodup heligible

/-- The high bound step alone: a mesh above `D_high` is pruned, any other is kept. -/
private def pruneHigh (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (rank : Rank) (out m : List PeerId) : List PeerId :=
  if p.D_high < m.length then keepPeers p c sel rank out m else m

/-- The high bound step keeps a mesh within `D_high`, with no deficit an allowed peer can fill. -/
private theorem pruneHigh_spec {allowed : PeerId → Prop} {out : List PeerId}
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high) (hc : c.dOut ≤ p.D)
    (hsel : sel.Lawful) (order : Rank) (hnodup : m.Nodup) (hready : Ready p c out allowed m) :
    Ready p c out allowed (pruneHigh p c sel order out m) ∧
      (pruneHigh p c sel order out m).length ≤ p.D_high := by
  unfold pruneHigh
  split
  next h =>
    have hlarge := Nat.le_trans hD (Nat.le_of_lt h)
    obtain ⟨hsize, -⟩ := keepPeers_spec hsel hc hnodup hlarge order out
    exact ⟨ready_keepPeers hDlow hc hsel order hnodup hlarge hready, hsize.symm ▸ hD⟩
  next h => exact ⟨hready, Nat.le_of_not_gt h⟩

/-- On a mesh that no allowed peer can fill, a heartbeat runs only the high bound step. -/
private theorem meshAfter_eq_pruneHigh {allowed : PeerId → Prop}
    -- The low bound is at most the target, the target at most the high bound.
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    -- The outbound count is at most the target.
    (hc : c.dOut ≤ p.D)
    -- The choice is lawful and the mesh holds no peer twice.
    (hsel : sel.Lawful) (order : Rank) (hnodup : (peersOf s.mesh t).Nodup)
    -- No mesh peer has a negative score.
    (hpositive : ∀ q ∈ peersOf s.mesh t, (standing q).negative = false)
    -- Every eligible peer is allowed.
    (hallowed : ∀ q, Eligible standing now s t q → allowed q)
    -- No allowed peer can fill a deficit of the mesh.
    (hready : Ready p c s.outbound allowed (peersOf s.mesh t)) :
    -- The maintained mesh is the mesh after the high bound step alone.
    meshAfter p c sel order standing now s t =
      pruneHigh p c sel order s.outbound (peersOf s.mesh t) := by
  let old := peersOf s.mesh t
  have hfill :
      (if old.length < p.D_low then
        old ++ sel (p.D - old.length) (graftCandidates standing now s t old)
      else old) = old := by
    split
    next hsmall =>
      suffices sel (p.D - old.length) (graftCandidates standing now s t old) = [] by
        rw [this, List.append_nil]
      apply sel_eq_nil hsel
      intro q h
      obtain ⟨hmay, hmiss⟩ := mem_graftCandidates_iff.mp h
      exact Nat.not_le.mpr hsmall (hready q (hallowed q hmay) hmiss).1
    next => rfl
  let pruned := pruneHigh p c sel order s.outbound old
  have hok : Ready p c s.outbound allowed pruned :=
    (pruneHigh_spec hDlow hD hc hsel order hnodup hready).1
  dsimp only [meshAfter]
  rw [nonNegativeMesh_eq hnodup hpositive, hfill]
  change (if p.D_low ≤ pruned.length ∧ (pruned.filter (· ∈ s.outbound)).length < c.dOut then
      pruned ++ sel (c.dOut - (pruned.filter (· ∈ s.outbound)).length)
        ((graftCandidates standing now s t pruned).filter (· ∈ s.outbound))
    else pruned) = pruned
  split
  next hadd =>
    suffices sel (c.dOut - (pruned.filter (· ∈ s.outbound)).length)
        ((graftCandidates standing now s t pruned).filter (· ∈ s.outbound)) = [] by
      rw [this, List.append_nil]
    apply sel_eq_nil hsel
    intro q h
    obtain ⟨hmem, houter⟩ := List.mem_filter.mp h
    obtain ⟨hmay, hmiss⟩ := mem_graftCandidates_iff.mp hmem
    exact Nat.not_le.mpr hadd.2 ((hok q (hallowed q hmay) hmiss).2 (of_decide_eq_true houter))
  next => rfl

/-- The mesh of a joined topic after a heartbeat is its maintained mesh. -/
private theorem peersOf_heartbeat_mesh_of_mem (p : GossipsubParameters) (c : ClientChoices)
    (sel : Select) (rank : Rank) (standing : PeerId → Standing) (now : Nat) (s : RouterState)
    (ht : t ∈ s.topics) :
    peersOf (heartbeat p c sel rank standing now s).1.mesh t =
      meshAfter p c sel rank standing now s t :=
  (peersOf_heartbeat_mesh p c sel rank standing now s t).trans (ite_eq_left ht)

/-- A heartbeat never ends a backoff earlier. -/
private theorem backoffEnd_le_heartbeat (p : GossipsubParameters) (c : ClientChoices)
    (sel : Select) (rank : Rank) (standing : PeerId → Standing) (now : Nat) (s : RouterState)
    (t : String) (q : PeerId) :
    backoffEnd s.backoff t q ≤
      backoffEnd (heartbeat p c sel rank standing now s).1.backoff t q := by
  dsimp only [heartbeat]
  exact foldl_inv _ (fun b => backoffEnd s.backoff t q ≤ backoffEnd b t q) _
    (fun b (x : String × List PeerId × List PeerId) _ h =>
      Nat.le_trans h (backoffEnd_fold_mono x.1 _ x.2.2 t q b)) (Nat.le_refl _)

/-- A peer eligible on a later state with longer backoffs was eligible on the earlier one. -/
private theorem eligible_of_later {r : RouterState} {first : Nat}
    (hpeers : r.peerTopics = s.peerTopics) (hexplicit : r.explicit = s.explicit)
    (hmono : backoffEnd s.backoff t q ≤ backoffEnd r.backoff t q)
    (hnarrow : q ∈ topicPeers s t → graftable standing now s t q = true →
      graftable standing first s t q = true)
    (heligible : Eligible standing now r t q) : Eligible standing first s t q := by
  obtain ⟨hmem, hlive⟩ := heligible
  have h : q ∈ topicPeers s t := by simpa only [topicPeers, hpeers] using hmem
  refine ⟨h, hnarrow h ?_⟩
  simp only [graftable, Bool.and_eq_true, decide_eq_true_eq, hexplicit] at hlive ⊢
  exact ⟨hlive.1, Nat.le_trans hmono hlive.2⟩

/-- After two heartbeats, the second has run only the high bound step on a joined mesh. -/
private theorem twoHeartbeats_spec {sel₁ sel₂ : Select} {rank₁ rank₂ : Rank} {now₁ now₂ : Nat}
    -- The low bound is at most the target, the target at most the high bound.
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    -- The outbound count is at most the target.
    (hc : c.dOut ≤ p.D)
    -- Both choices are lawful.
    (hsel₁ : sel₁.Lawful) (hsel₂ : sel₂.Lawful)
    -- The topic is joined, and none of its peers becomes graftable between the two times.
    (ht : t ∈ s.topics) (hnarrow : ∀ q ∈ topicPeers s t,
      graftable standing now₂ s t q = true → graftable standing now₁ s t q = true) :
    -- The mesh after the first heartbeat, then after the second.
    let old := peersOf (heartbeat p c sel₁ rank₁ standing now₁ s).1.mesh t
    let next := peersOf (heartbeat p c sel₂ rank₂ standing now₂
      (heartbeat p c sel₁ rank₁ standing now₁ s).1).1.mesh t
    -- The second is the first after the high bound step, and holds at most `D_high` peers.
    next = pruneHigh p c sel₂ rank₂ s.outbound old ∧ next.length ≤ p.D_high := by
  intro old next
  let r := (heartbeat p c sel₁ rank₁ standing now₁ s).1
  have hnodup : old.Nodup := heartbeat_mesh_nodup p c sel₁ rank₁ standing now₁ s hsel₁ t
  have hpositive : ∀ q ∈ old, (standing q).negative = false :=
    fun _ h => heartbeat_no_negative p c sel₁ rank₁ standing now₁ s hsel₁ h
  have hallowed : ∀ q, Eligible standing now₂ r t q → Eligible standing now₁ s t q :=
    fun q => eligible_of_later rfl rfl
      (backoffEnd_le_heartbeat p c sel₁ rank₁ standing now₁ s t q) (hnarrow q)
  have hready : Ready p c s.outbound (Eligible standing now₁ s t) old := by
    rw [show old = _ from peersOf_heartbeat_mesh_of_mem p c sel₁ rank₁ standing now₁ s ht]
    exact meshAfter_ready hDlow hD hc hsel₁
  have hstep : next = pruneHigh p c sel₂ rank₂ s.outbound old :=
    (peersOf_heartbeat_mesh_of_mem p c sel₂ rank₂ standing now₂ r ht).trans
      (meshAfter_eq_pruneHigh hDlow hD hc hsel₂ rank₂ hnodup hpositive hallowed hready)
  rw [hstep]
  exact ⟨rfl, (pruneHigh_spec hDlow hD hc hsel₂ rank₂ hnodup hready).2⟩

/-- Gossip announcements carry no GRAFT and no PRUNE. -/
private theorem gossipOf_no_graft_prune {u : PeerId × Control}
    (h : u ∈ gossipOf p c s t m) :
    u.2.graft = [] ∧ u.2.prune = [] := by
  unfold gossipOf at h
  cases e : s.mcache.gossipIds p.mcache_gossip t with
  | nil =>
    rw [e] at h
    exact (List.not_mem_nil h).elim
  | cons head tail =>
    rw [e] at h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, rfl⟩

/-- A heartbeat that keeps each joined mesh keeps the backoffs, with no event, GRAFT or PRUNE. -/
private theorem heartbeat_quiet_of_mesh_eq (p : GossipsubParameters) (c : ClientChoices)
    (sel : Select) (rank : Rank) (standing : PeerId → Standing) (now : Nat) (s : RouterState)
    (hmesh : ∀ t ∈ s.topics,
      peersOf (heartbeat p c sel rank standing now s).1.mesh t = peersOf s.mesh t) :
    let res := heartbeat p c sel rank standing now s
    res.1.backoff = s.backoff ∧ res.2.events = [] ∧
      ∀ u ∈ res.2.control, u.2.graft = [] ∧ u.2.prune = [] := by
  let changes := (heartbeat p c sel rank standing now s).1.mesh.map fun (t, new) =>
    (t, new.filter (· ∉ peersOf s.mesh t), (peersOf s.mesh t).filter (· ∉ new))
  have hempty : ∀ x ∈ changes, x.2.1 = [] ∧ x.2.2 = [] := by
    intro x hx
    obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    have hsame := (peersOf_heartbeat_mesh_of_mem p c sel rank standing now s ht).symm.trans
      (hmesh t ht)
    have hnone : (peersOf s.mesh t).filter (· ∉ peersOf s.mesh t) = [] :=
      List.filter_eq_nil_iff.mpr fun _ h hno => (of_decide_eq_true hno) h
    dsimp only
    rw [hsame]
    exact ⟨hnone, hnone⟩
  intro res
  refine ⟨?_, ?_, ?_⟩
  · exact foldl_inv changes (· = s.backoff) _ (fun b x hx h => by
      dsimp only
      rw [(hempty x hx).2, List.foldl_nil]
      exact h) rfl
  · apply List.append_eq_nil_iff.mpr
    exact ⟨List.flatMap_eq_nil_iff.mpr (fun x h => by simp only [(hempty x h).1, List.map_nil]),
      List.flatMap_eq_nil_iff.mpr (fun x h => by simp only [(hempty x h).2, List.map_nil])⟩
  · intro u hu
    rcases List.mem_append.mp hu with hmsgs | hgossip
    · rcases List.mem_append.mp hmsgs with hsent | hsent
      · obtain ⟨x, hx, hux⟩ := List.mem_flatMap.mp hsent
        simp [(hempty x hx).1] at hux
      · obtain ⟨x, hx, hux⟩ := List.mem_flatMap.mp hsent
        simp [(hempty x hx).2] at hux
    · obtain ⟨_, _, hux⟩ := List.mem_flatMap.mp hgossip
      exact gossipOf_no_graft_prune hux

/-- On bounded meshes without a deficit that a peer can fill, a heartbeat keeps each joined mesh. -/
private theorem heartbeat_mesh_eq_of_exhausted (hsel : sel.Lawful)
    (hform : MeshesBounded p standing s) (hexhausted : MeshDeficitsExhausted p c standing s now) :
    ∀ t ∈ s.topics,
      peersOf (heartbeat p c sel rank standing now s).1.mesh t = peersOf s.mesh t := by
  intro t ht
  obtain ⟨hnodup, hpositive, hbound⟩ := hform t ht
  have hready := meshDeficitsExhausted_iff.mp hexhausted t ht
  rw [peersOf_heartbeat_mesh_of_mem p c sel rank standing now s ht]
  dsimp only [meshAfter]
  rw [nonNegativeMesh_eq hnodup hpositive]
  -- The low bound step adds no peer: none outside the mesh can fill its deficit.
  have hfill : (if (peersOf s.mesh t).length < p.D_low then
        peersOf s.mesh t ++ sel (p.D - (peersOf s.mesh t).length)
          (graftCandidates standing now s t (peersOf s.mesh t))
      else peersOf s.mesh t) = peersOf s.mesh t := by
    split
    next hsmall =>
      rw [sel_eq_nil hsel _ _ fun q h => by
        obtain ⟨hmay, hmiss⟩ := mem_graftCandidates_iff.mp h
        exact Nat.not_le.mpr hsmall (hready q hmay hmiss).1, List.append_nil]
    next => rfl
  rw [hfill, ite_eq_right (Nat.not_lt.mpr hbound)]
  -- The outbound quota step adds no peer either.
  split
  next hadd =>
    rw [sel_eq_nil hsel _ _ fun q h => by
      obtain ⟨hmem, houter⟩ := List.mem_filter.mp h
      obtain ⟨hmay, hmiss⟩ := mem_graftCandidates_iff.mp hmem
      exact Nat.not_le.mpr hadd.2 ((hready q hmay hmiss).2 (of_decide_eq_true houter)),
      List.append_nil]
  next => rfl

/-- A heartbeat that keeps each joined mesh starts from bounded meshes. -/
private theorem meshesBounded_of_mesh_eq (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    (hc : c.dOut ≤ p.D) (hsel : sel.Lawful)
    (hmesh : ∀ t ∈ s.topics,
      peersOf (heartbeat p c sel rank standing now s).1.mesh t = peersOf s.mesh t) :
    MeshesBounded p standing s := by
  intro t ht
  have hnodup := heartbeat_mesh_nodup p c sel rank standing now s hsel t
  have hpositive : ∀ q ∈ peersOf (heartbeat p c sel rank standing now s).1.mesh t,
      (standing q).negative = false :=
    fun _ h => heartbeat_no_negative p c sel rank standing now s hsel h
  rw [hmesh t ht] at hnodup hpositive
  refine ⟨hnodup, hpositive, Nat.le_of_not_gt fun hbig => ?_⟩
  have hfix := (hmesh t ht).symm.trans
    (peersOf_heartbeat_mesh_of_mem p c sel rank standing now s ht)
  dsimp only [meshAfter] at hfix
  rw [nonNegativeMesh_eq hnodup hpositive] at hfix
  generalize hm : peersOf s.mesh t = m at *
  have hnolow : ¬m.length < p.D_low := by omega
  rw [ite_eq_right hnolow, ite_eq_left hbig] at hfix
  -- A mesh above the high bound is pruned to `D` peers, below its size.
  obtain ⟨hsize, hincl⟩ := keepPeers_spec hsel hc hnodup (by omega) rank s.outbound
  generalize hk : keepPeers p c sel rank s.outbound m = k at hfix hsize hincl
  split at hfix
  next hadd =>
    -- The quota grafts an outbound peer that the pruning would have kept: a contradiction.
    generalize hX : sel (c.dOut - (k.filter (· ∈ s.outbound)).length)
      ((graftCandidates standing now s t k).filter (· ∈ s.outbound)) = X at hfix
    have hlen : m.length = k.length + X.length := by
      rw [hfix]
      exact List.length_append
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := X) (by omega)
    obtain ⟨hxc, hxo⟩ := List.mem_filter.mp ((hsel _ _).1.subset (hX ▸ hx))
    have hxm : x ∈ m := by
      rw [hfix]
      exact List.mem_append_right _ hx
    exact (mem_graftCandidates_iff.mp hxc).2 (hincl hadd.2 (List.mem_filter.mpr ⟨hxm, hxo⟩))
  next =>
    have : m.length = k.length := congrArg List.length hfix
    omega

/-- A heartbeat that names no GRAFT event leaves no deficit that a peer can fill. -/
private theorem exhausted_of_no_graft (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    (hc : c.dOut ≤ p.D) (hsel : sel.Lawful)
    (hnone : ∀ t q, (q, ScoreEvent.graft t) ∉ (heartbeat p c sel rank standing now s).2.events) :
    MeshDeficitsExhausted p c standing s now := by
  refine meshDeficitsExhausted_iff.mpr fun t ht q heligible habsent => ?_
  let next := peersOf (heartbeat p c sel rank standing now s).1.mesh t
  have hsub : next ⊆ peersOf s.mesh t := by
    intro r hr
    apply Classical.byContradiction
    intro hmissing
    exact hnone t r (heartbeat_graft_event p c sel rank standing now s hr hmissing)
  have hok : Ready p c s.outbound (Eligible standing now s t) next := by
    rw [show next = _ from peersOf_heartbeat_mesh_of_mem p c sel rank standing now s ht]
    exact meshAfter_ready hDlow hD hc hsel
  obtain ⟨hlow, hout⟩ := hok q heligible (fun h => habsent (hsub h))
  have hnodup : next.Nodup := heartbeat_mesh_nodup p c sel rank standing now s hsel t
  refine ⟨Nat.le_trans hlow (hnodup.length_le_of_subset hsub), fun h => ?_⟩
  refine Nat.le_trans (hout h) (List.Nodup.length_le_of_subset (hnodup.filter _) ?_)
  intro r hr
  exact List.mem_filter.mpr ⟨hsub (List.mem_filter.mp hr).1, (List.mem_filter.mp hr).2⟩

/-- After two heartbeats, the second has only pruned a joined mesh of the first above `D_high`.

It keeps a mesh of at most `D_high` peers, and prunes a larger one as an oversubscribed mesh. -/
theorem twoHeartbeats_mesh_eq (p : GossipsubParameters) (c : ClientChoices)
    -- The low bound is at most the target, the target at most the high bound.
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    -- The outbound count is at most the target.
    (hc : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing)
    -- The two heartbeats choose lawfully, at the times `now₁` and then `now₂`.
    (sel₁ sel₂ : Select) (rank₁ rank₂ : Rank) (hsel₁ : sel₁.Lawful) (hsel₂ : sel₂.Lawful)
    (now₁ now₂ : Nat)
    -- The topic is joined.
    {t : String} (ht : t ∈ s.topics)
    -- No peer of the topic becomes graftable between the two times.
    (hnarrow : ∀ q ∈ topicPeers s t,
      graftable standing now₂ s t q = true → graftable standing now₁ s t q = true) :
    -- The second mesh is the first if it holds at most `D_high` peers, else the first pruned.
    peersOf (heartbeat p c sel₂ rank₂ standing now₂
        (heartbeat p c sel₁ rank₁ standing now₁ s).1).1.mesh t =
      if p.D_high < (peersOf (heartbeat p c sel₁ rank₁ standing now₁ s).1.mesh t).length then
        keepPeers p c sel₂ rank₂ s.outbound
          (peersOf (heartbeat p c sel₁ rank₁ standing now₁ s).1.mesh t)
      else peersOf (heartbeat p c sel₁ rank₁ standing now₁ s).1.mesh t :=
  (twoHeartbeats_spec hDlow hD hc hsel₁ hsel₂ ht hnarrow).1

/-- After two heartbeats, the meshes are bounded: each joined one holds at most `D_high` peers. -/
theorem twoHeartbeats_meshesBounded (p : GossipsubParameters) (c : ClientChoices)
    -- The low bound is at most the target, the target at most the high bound.
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    -- The outbound count is at most the target.
    (hc : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing)
    -- The two heartbeats choose lawfully, at the times `now₁` and then `now₂`.
    (sel₁ sel₂ : Select) (rank₁ rank₂ : Rank) (hsel₁ : sel₁.Lawful) (hsel₂ : sel₂.Lawful)
    (now₁ now₂ : Nat)
    -- No peer of a joined topic becomes graftable between the two times.
    (hnarrow : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing now₂ s t q = true → graftable standing now₁ s t q = true) :
    -- The router after the second heartbeat has bounded meshes.
    MeshesBounded p standing
      (heartbeat p c sel₂ rank₂ standing now₂ (heartbeat p c sel₁ rank₁ standing now₁ s).1).1 := by
  intro t (ht : t ∈ s.topics)
  refine ⟨heartbeat_mesh_nodup p c sel₂ rank₂ standing now₂ _ hsel₂ t,
    fun _ hq => heartbeat_no_negative p c sel₂ rank₂ standing now₂ _ hsel₂ hq, ?_⟩
  exact (twoHeartbeats_spec (s := s) (rank₁ := rank₁) (rank₂ := rank₂) hDlow hD hc hsel₁ hsel₂
    ht (hnarrow t ht)).2

/-- After a heartbeat, no deficit can be filled at a time with no newly graftable peer. -/
theorem heartbeat_meshDeficitsExhausted (p : GossipsubParameters) (c : ClientChoices)
    -- The low bound is at most the target, the target at most the high bound.
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    -- The outbound count is at most the target.
    (hc : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing)
    -- The heartbeat chooses lawfully, at the time `now`.
    (sel : Select) (rank : Rank) (hsel : sel.Lawful) (now : Nat)
    -- Every peer of a joined topic graftable at `time` was graftable at `now`.
    (time : Nat) (htime : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing time s t q = true → graftable standing now s t q = true) :
    -- At `time`, no graftable peer can fill a low or outbound deficit of a joined mesh.
    MeshDeficitsExhausted p c standing (heartbeat p c sel rank standing now s).1 time := by
  intro t ht q hq hlive habsent
  have heligible := eligible_of_later (s := s) (r := (heartbeat p c sel rank standing now s).1)
    (now := time) rfl rfl (backoffEnd_le_heartbeat p c sel rank standing now s t q)
    (htime t ht q) ⟨hq, hlive⟩
  rw [peersOf_heartbeat_mesh_of_mem p c sel rank standing now s ht] at habsent ⊢
  exact meshAfter_ready hDlow hD hc hsel q heligible habsent

/-- A heartbeat keeps each joined mesh exactly when the meshes are bounded and none has a deficit.

It compares the lists of mesh peers, so the joined meshes are a fixed point exactly there. -/
theorem heartbeat_meshes_fixed_iff (p : GossipsubParameters) (c : ClientChoices)
    -- The low bound is at most the target, the target at most the high bound.
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    -- The outbound count is at most the target.
    (hc : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing)
    -- The heartbeat chooses lawfully, at the time `now`.
    (sel : Select) (rank : Rank) (hsel : sel.Lawful) (now : Nat) :
    -- It keeps each joined mesh exactly when they are bounded and no deficit can be filled.
    (∀ t ∈ s.topics,
        peersOf (heartbeat p c sel rank standing now s).1.mesh t = peersOf s.mesh t) ↔
      MeshesBounded p standing s ∧ MeshDeficitsExhausted p c standing s now := by
  refine ⟨fun hmesh => ⟨meshesBounded_of_mesh_eq hDlow hD hc hsel hmesh,
    exhausted_of_no_graft (rank := rank) hDlow hD hc hsel fun _ _ => ?_⟩,
    fun ⟨hform, hexhausted⟩ => heartbeat_mesh_eq_of_exhausted hsel hform hexhausted⟩
  rw [(heartbeat_quiet_of_mesh_eq p c sel rank standing now s hmesh).2.1]
  simp

/-- On bounded meshes, a heartbeat names no GRAFT event exactly when no deficit can be filled. -/
theorem heartbeat_noGraft_iff_of_meshesBounded (p : GossipsubParameters) (c : ClientChoices)
    -- The low bound is at most the target, the target at most the high bound.
    (hDlow : p.D_low ≤ p.D) (hD : p.D ≤ p.D_high)
    -- The outbound count is at most the target.
    (hc : c.dOut ≤ p.D)
    -- The meshes of the router are bounded.
    (s : RouterState) (standing : PeerId → Standing) (hform : MeshesBounded p standing s)
    -- The heartbeat chooses lawfully, at the time `now`.
    (sel : Select) (rank : Rank) (hsel : sel.Lawful) (now : Nat) :
    -- It names no GRAFT event exactly when no deficit can be filled at `now`.
    (∀ t q, (q, ScoreEvent.graft t) ∉ (heartbeat p c sel rank standing now s).2.events) ↔
      MeshDeficitsExhausted p c standing s now := by
  refine ⟨exhausted_of_no_graft (rank := rank) hDlow hD hc hsel, fun hexhausted _ _ => ?_⟩
  rw [(heartbeat_quiet_of_mesh_eq p c sel rank standing now s
    (heartbeat_mesh_eq_of_exhausted hsel hform hexhausted)).2.1]
  simp

/-- On bounded meshes, a heartbeat without a deficit to fill keeps the backoffs.

It names no event for the score, sends no GRAFT or PRUNE, and leaves the meshes bounded. -/
theorem heartbeat_quiet_of_meshesBounded (p : GossipsubParameters) (c : ClientChoices)
    -- The meshes of the router are bounded.
    (s : RouterState) (standing : PeerId → Standing) (hform : MeshesBounded p standing s)
    -- The heartbeat chooses lawfully, at the time `now`.
    (sel : Select) (rank : Rank) (hsel : sel.Lawful) (now : Nat)
    -- No deficit can be filled at `now`.
    (hexhausted : MeshDeficitsExhausted p c standing s now) :
    -- The router and output of the heartbeat.
    let res := heartbeat p c sel rank standing now s
    -- The backoffs stay, and the score reads no event.
    res.1.backoff = s.backoff ∧ res.2.events = [] ∧
      -- No control message carries a GRAFT or a PRUNE.
      (∀ msg ∈ res.2.control, msg.2.graft = [] ∧ msg.2.prune = []) ∧
      -- The meshes of the router after the heartbeat are bounded.
      MeshesBounded p standing res.1 := by
  intro res
  have hmesh := heartbeat_mesh_eq_of_exhausted (rank := rank) hsel hform hexhausted
  obtain ⟨hback, hevents, hcontrol⟩ := heartbeat_quiet_of_mesh_eq p c sel rank standing now s hmesh
  refine ⟨hback, hevents, hcontrol, fun t ht => ?_⟩
  have hsame : peersOf res.1.mesh t = peersOf s.mesh t := hmesh t ht
  rw [hsame]
  exact hform t ht

end EthLib.Networking.Proofs.Gossip.Heartbeat
