module

public import EthLib.Networking.Proofs.Gossip.Heartbeat

/-!
# `Networking.Proofs.Gossip.HeartbeatRest`

Two heartbeats settle every joined mesh when eligibility does not widen between them.

Afterward, a heartbeat changes no mesh or backoff exactly when no peer can fill a deficit.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Heartbeat

open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Router

variable {p : GossipsubParameters} {c : ClientChoices} {sel : Select} {rank : Rank}
  {standing : PeerId → Standing} {now : Nat} {s : RouterState} {t : String}
  {out m : List PeerId} {q : PeerId}

private theorem fullChoice (law : sel.Lawful) {n : Nat} (inPool : q ∈ m)
    (missed : q ∉ sel n m) : (sel n m).length = n := by
  obtain ⟨sub, size⟩ := law n m
  have small : (sel n m).length < m.length := by
    apply Nat.lt_of_not_ge
    intro h
    exact missed ((sub.eq_of_length_le h).symm ▸ inPool)
  omega

private theorem partitionSize (m out : List PeerId) :
    (m.filter (· ∈ out)).length + (m.filter (· ∉ out)).length = m.length := by
  induction m with
  | nil => rfl
  | cons q l ih =>
    by_cases h : q ∈ out <;> simp [h] at ih ⊢ <;> omega

private theorem outboundOnly (m out : List PeerId) (h : ∀ q ∈ m, q ∈ out) :
    m.filter (· ∈ out) = m :=
  List.filter_eq_self.mpr fun q mem => decide_eq_true (h q mem)

private theorem clean (unique : (peersOf s.mesh t).Nodup)
    (positive : ∀ q ∈ peersOf s.mesh t, (standing q).negative = false) :
    nonNegativeMesh standing s t = peersOf s.mesh t := by
  have sub : (peersOf s.mesh t).eraseDups.Sublist (peersOf s.mesh t) :=
    EthLib.Base.eraseDupsBy_sublist (· == ·) _
  have all := unique.length_le_of_subset
    (l₂ := (peersOf s.mesh t).eraseDups) (fun _ h => List.mem_eraseDups.mpr h)
  rw [nonNegativeMesh, sub.eq_of_length_le all]
  exact List.filter_eq_self.mpr fun q mem => by simp [positive q mem]

private def pool (standing : PeerId → Standing) (now : Nat) (s : RouterState)
    (t : String) (q : PeerId) : Prop :=
  q ∈ topicPeers s t ∧ graftable standing now s t q = true

private theorem candidate :
    q ∈ graftCandidates standing now s t m ↔ pool standing now s t q ∧ q ∉ m := by
  simp [pool, graftCandidates, List.mem_eraseDups, and_assoc]

private def ready (p : GossipsubParameters) (c : ClientChoices) (out : List PeerId)
    (allowed : PeerId → Prop) (m : List PeerId) : Prop :=
  ∀ q, allowed q → q ∉ m →
    p.D_low ≤ m.length ∧ (q ∈ out → c.dOut ≤ (m.filter (· ∈ out)).length)

private theorem swap (kept out sorted : List PeerId) (target : Nat)
    -- The outbound target fits in the kept peer list.
    (fits : target ≤ kept.length) :
    -- Swapping non-outbound peers for outbound ones preserves size, membership, and exhaustion.
    let ins := kept.filter (· ∉ out)
    let outs := kept.filter (· ∈ out)
    let unused := (sorted.filter (· ∈ out)).filter (· ∉ kept)
    let extra := unused.take (min (target - outs.length) ins.length)
    let final := ins.take (ins.length - extra.length) ++ outs ++ extra
    -- The swapped list keeps the same length as `kept`.
    final.length = kept.length ∧
      -- Every element of the swapped list comes from `kept` or `sorted`.
      final ⊆ kept ++ sorted ∧
      -- Any remaining outbound shortfall means every outbound peer of `sorted` was included.
      ((final.filter (· ∈ out)).length < target → sorted.filter (· ∈ out) ⊆ final) := by
  intro ins outs unused extra final
  have split : outs.length + ins.length = kept.length := partitionSize kept out
  have taken : extra.length = min (min (target - outs.length) ins.length) unused.length :=
    List.length_take
  have included : extra ⊆ unused := (List.take_sublist _ _).subset
  refine ⟨?_, ?_, ?_⟩
  · simp only [final, List.length_append, List.length_take]
    omega
  · intro q mem
    simp only [final, List.mem_append] at mem
    rcases mem with (a | b) | e
    · exact List.mem_append_left _ (List.mem_filter.mp (List.mem_of_mem_take a)).1
    · exact List.mem_append_left _ (List.mem_filter.mp b).1
    · exact List.mem_append_right _ (List.mem_filter.mp (List.mem_filter.mp (included e)).1).1
  · intro short
    have outOnly : outs.filter (· ∈ out) = outs :=
      outboundOnly _ _ fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have moreOnly : extra.filter (· ∈ out) = extra :=
      outboundOnly _ _ fun _ h =>
        of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp (included h)).1).2
    simp only [final, List.filter_append, outOnly, moreOnly, List.length_append] at short
    have exhausted : extra = unused :=
      (List.take_sublist _ _).eq_of_length (show extra.length = unused.length by omega)
    intro q mem
    simp only [final, List.mem_append]
    by_cases h : q ∈ kept
    · exact Or.inl (Or.inr (List.mem_filter.mpr ⟨h, (List.mem_filter.mp mem).2⟩))
    · exact Or.inr (exhausted.symm ▸ List.mem_filter.mpr ⟨mem, decide_eq_true h⟩)

private theorem trim (law : sel.Lawful) (fits : c.dOut ≤ p.D) (distinct : m.Nodup)
    (large : p.D ≤ m.length) (order : Rank) (out : List PeerId) :
    let pruned := keepPeers p c sel order out m
    pruned.length = p.D ∧ pruned ⊆ m ∧
      ((pruned.filter (· ∈ out)).length < c.dOut → m.filter (· ∈ out) ⊆ pruned) := by
  let sorted := m.mergeSort order
  let best := sorted.take (min c.dScore p.D)
  let kept := best ++ sel (p.D - best.length) (m.filter (· ∉ best))
  have same := List.mergeSort_perm m order
  have picked : kept ⊆ m := by
    intro q mem
    rcases List.mem_append.mp mem with h | h
    · exact same.mem_iff.mp (List.mem_of_mem_take h)
    · exact (List.mem_filter.mp ((law _ _).1.subset h)).1
  have size : kept.length = p.D := by
    have b : best.length ≤ p.D := by
      rw [show best.length = min (min c.dScore p.D) sorted.length from List.length_take]
      omega
    have count : (m.filter (· ∈ best)).length ≤ best.length :=
      List.Nodup.length_le_of_subset (distinct.filter _) fun _ h =>
        of_decide_eq_true (List.mem_filter.mp h).2
    have both := partitionSize m best
    rw [show kept.length = _ from List.length_append, (law _ _).2]
    omega
  intro pruned
  obtain ⟨amount, fromEither, all⟩ :=
    swap kept out sorted c.dOut (size.symm ▸ fits)
  refine ⟨amount.trans size, ?_, ?_⟩
  · intro q h
    exact (List.mem_append.mp (fromEither h)).elim (fun e => picked e) same.mem_iff.mp
  · intro short q h
    exact all short ((same.filter _).mem_iff.mpr h)

private theorem afterTrim {allowed : PeerId → Prop} (low : p.D_low ≤ p.D)
    (fits : c.dOut ≤ p.D) (law : sel.Lawful) (order : Rank) (distinct : m.Nodup)
    (large : p.D ≤ m.length) (ok : ready p c out allowed m) :
    ready p c out allowed (keepPeers p c sel order out m) := by
  obtain ⟨size, _, incl⟩ := trim law fits distinct large order out
  intro q permitted missing
  refine ⟨(size.symm ▸ low), fun outer => Nat.le_of_not_gt (fun short => ?_)⟩
  have absent : q ∉ m := fun mem =>
    missing (incl short (List.mem_filter.mpr ⟨mem, decide_eq_true outer⟩))
  have count := (ok q permitted absent).2 outer
  refine Nat.not_le.mpr short (Nat.le_trans count
    (List.Nodup.length_le_of_subset (distinct.filter _) ?_))
  exact fun _ h => List.mem_filter.mpr ⟨incl short h, (List.mem_filter.mp h).2⟩

private theorem afterFill
    -- The mesh parameters are ordered and outbound quota fits `D`.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    -- The selector is lawful and the starting mesh has no duplicates.
    (law : sel.Lawful) (order : Rank) (distinct : m.Nodup)
    -- The peer `q` is eligible to be grafted.
    (go : pool standing now s t q) :
    -- If `q` is still outside the mesh after fill and prune, the mesh has at least `D_low` peers.
    let mid := if m.length < p.D_low then
        m ++ sel (p.D - m.length) (graftCandidates standing now s t m)
      else m
    let next := if p.D_high < mid.length then keepPeers p c sel order s.outbound mid else mid
    q ∉ next → p.D_low ≤ next.length := by
  dsimp only
  by_cases need : m.length < p.D_low
  · rw [ite_eq_left need]
    let l := graftCandidates standing now s t m
    let k := p.D - m.length
    have upto : (m ++ sel k l).length ≤ p.D_high := by
      rw [List.length_append, (law _ _).2]
      unfold k
      omega
    rw [ite_eq_right (Nat.not_lt.mpr upto)]
    intro missing
    have orig : q ∉ m := fun h => missing (List.mem_append_left _ h)
    have left : q ∉ sel k l := fun h => missing (List.mem_append_right _ h)
    have exactSize := fullChoice law (candidate.mpr ⟨go, orig⟩) left
    rw [List.length_append, exactSize]
    unfold k
    omega
  · rw [ite_eq_right need]
    intro _
    split
    next over =>
      have large : p.D ≤ m.length := by omega
      rw [(trim law fits distinct large order s.outbound).1]
      exact low
    next => omega

private theorem afterQuota (law : sel.Lawful) (m : List PeerId)
    (enough : ∀ q, pool standing now s t q → q ∉ m → p.D_low ≤ m.length) :
    let n := (m.filter (· ∈ s.outbound)).length
    let next := if p.D_low ≤ m.length ∧ n < c.dOut then
        m ++ sel (c.dOut - n) ((graftCandidates standing now s t m).filter (· ∈ s.outbound))
      else m
    ready p c s.outbound (pool standing now s t) next := by
  intro n next q go missing
  by_cases need : p.D_low ≤ m.length ∧ n < c.dOut
  · let rest := (graftCandidates standing now s t m).filter (· ∈ s.outbound)
    let chosen := sel (c.dOut - n) rest
    have added : next = m ++ chosen := ite_eq_left need
    rw [added, List.mem_append, not_or] at missing
    rw [added, List.length_append]
    refine ⟨Nat.le_trans need.1 (Nat.le_add_right _ _), fun h => ?_⟩
    have available : q ∈ rest :=
      List.mem_filter.mpr ⟨candidate.mpr ⟨go, missing.1⟩, decide_eq_true h⟩
    have taken : chosen.length = c.dOut - n := fullChoice law available missing.2
    have only : chosen.filter (· ∈ s.outbound) = chosen := by
      apply outboundOnly
      intro a mem
      exact of_decide_eq_true (List.mem_filter.mp ((law _ _).1.subset mem)).2
    rw [List.filter_append, only, List.length_append, taken]
    change c.dOut ≤ n + (c.dOut - n)
    omega
  · have same : next = m := ite_eq_right need
    rw [same] at missing ⊢
    have lower := enough q go missing
    exact ⟨lower, fun _ => Nat.le_of_not_gt fun less => need ⟨lower, less⟩⟩

private theorem firstReady (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high)
    (fits : c.dOut ≤ p.D) (law : sel.Lawful) :
    ready p c s.outbound (pool standing now s t) (meshAfter p c sel rank standing now s t) := by
  have distinct : (nonNegativeMesh standing s t).Nodup :=
    (EthLib.Base.nodup_eraseDups _).filter _
  unfold meshAfter
  exact afterQuota law _ fun _ go => afterFill low high fits law rank distinct go

private def compact (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (rank : Rank) (out m : List PeerId) :=
  if p.D_high < m.length then keepPeers p c sel rank out m else m

private theorem compactFacts {allowed : PeerId → Prop}
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (law : sel.Lawful) (order : Rank) (distinct : m.Nodup) (ok : ready p c out allowed m) :
    let next := compact p c sel order out m
    ready p c out allowed next ∧ next.length ≤ p.D_high ∧ next ⊆ m ∧
      (p.D_high < m.length → next.length = p.D) := by
  dsimp only [compact]
  split
  next h =>
    have large := Nat.le_trans high (Nat.le_of_lt h)
    obtain ⟨size, incl, _⟩ := trim law fits distinct large order out
    exact ⟨afterTrim low fits law order distinct large ok, size.symm ▸ high, incl, fun _ => size⟩
  next h => exact ⟨ok, Nat.le_of_not_gt h, List.Subset.refl _, fun h' => (h h').elim⟩

private theorem chooseNone (law : sel.Lawful) (n : Nat) (l : List PeerId)
    (empty : ∀ q ∈ l, False) : sel n l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun q h => empty q ((law n l).1.subset h)

private theorem hold {allowed : PeerId → Prop}
    -- The mesh parameters are ordered and outbound quota fits `D`.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    -- The selector is lawful and the mesh has no duplicates.
    (law : sel.Lawful) (order : Rank) (distinct : (peersOf s.mesh t).Nodup)
    -- No mesh peer has a negative score.
    (positive : ∀ q ∈ peersOf s.mesh t, (standing q).negative = false)
    -- Every currently eligible peer belongs to `allowed`.
    (fewer : ∀ q, pool standing now s t q → allowed q)
    -- Existing deficits are already exhausted for every allowed peer.
    (prev : ready p c s.outbound allowed (peersOf s.mesh t)) :
    -- The heartbeat mesh update reduces to pruning alone.
    meshAfter p c sel order standing now s t =
      compact p c sel order s.outbound (peersOf s.mesh t) := by
  let old := peersOf s.mesh t
  have fill :
      (if old.length < p.D_low then
        old ++ sel (p.D - old.length) (graftCandidates standing now s t old)
      else old) = old := by
    split
    next small =>
      suffices sel (p.D - old.length) (graftCandidates standing now s t old) = [] by
        rw [this, List.append_nil]
      apply chooseNone law
      intro q h
      obtain ⟨may, miss⟩ := candidate.mp h
      exact Nat.not_le.mpr small (prev q (fewer q may) miss).1
    next => rfl
  let l := compact p c sel order s.outbound old
  have ok : ready p c s.outbound allowed l :=
    (compactFacts low high fits law order distinct prev).1
  dsimp only [meshAfter]
  rw [clean distinct positive, fill]
  change (if p.D_low ≤ l.length ∧ (l.filter (· ∈ s.outbound)).length < c.dOut then
      l ++ sel (c.dOut - (l.filter (· ∈ s.outbound)).length)
        ((graftCandidates standing now s t l).filter (· ∈ s.outbound))
    else l) = l
  split
  next add =>
    suffices sel (c.dOut - (l.filter (· ∈ s.outbound)).length)
        ((graftCandidates standing now s t l).filter (· ∈ s.outbound)) = [] by
      rw [this, List.append_nil]
    apply chooseNone law
    intro q h
    obtain ⟨mem, outer⟩ := List.mem_filter.mp h
    obtain ⟨may, miss⟩ := candidate.mp mem
    exact Nat.not_le.mpr add.2 ((ok q (fewer q may) miss).2 (of_decide_eq_true outer))
  next => rfl

private theorem tabulate (topics : List String) (f : String → List PeerId) (t : String) :
    peersOf (topics.map fun k => (k, f k)) t = if t ∈ topics then f t else [] := by
  unfold peersOf
  induction topics with
  | nil => rfl
  | cons k rest ih =>
    by_cases same : t = k
    · subst k
      simp
    · have diff : (t == k) = false := by simpa using same
      simpa only [List.map_cons, List.lookup, diff, List.mem_cons, same, false_or] using ih

private theorem readMesh (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (rank : Rank) (standing : PeerId → Standing) (now : Nat) (s : RouterState)
    (joined : t ∈ s.topics) :
    peersOf (heartbeat p c sel rank standing now s).1.mesh t =
      meshAfter p c sel rank standing now s t :=
  (tabulate s.topics (meshAfter p c sel rank standing now s) t).trans (ite_eq_left joined)

private theorem canonical (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (rank : Rank) (standing : PeerId → Standing) (now : Nat) (s : RouterState) :
    let r := (heartbeat p c sel rank standing now s).1
    r.mesh = r.topics.map fun t => (t, peersOf r.mesh t) := by
  intro r
  refine List.map_congr_left (l := s.topics)
    (f := fun t => (t, meshAfter p c sel rank standing now s t)) ?_
  exact fun t h => congrArg (t, ·) (readMesh p c sel rank standing now s h).symm

private theorem later (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (rank : Rank) (standing : PeerId → Standing) (now : Nat) (s : RouterState)
    (t : String) (q : PeerId) :
    backoffEnd s.backoff t q ≤
      backoffEnd (heartbeat p c sel rank standing now s).1.backoff t q := by
  dsimp only [heartbeat]
  exact foldl_inv _ (fun b => backoffEnd s.backoff t q ≤ backoffEnd b t q) _
    (fun b (x : String × List PeerId × List PeerId) _ h =>
      Nat.le_trans h (backoffEnd_fold_mono x.1 _ x.2.2 t q b)) (Nat.le_refl _)

private theorem eligibleBefore {r : RouterState} {first : Nat}
    (same : r.peerTopics = s.peerTopics) (fixed : r.explicit = s.explicit)
    (mono : backoffEnd s.backoff t q ≤ backoffEnd r.backoff t q)
    (noNew : q ∈ topicPeers s t → graftable standing now s t q = true →
      graftable standing first s t q = true)
    (e : pool standing now r t q) : pool standing first s t q := by
  obtain ⟨mem, live⟩ := e
  have h : q ∈ topicPeers s t := by simpa only [topicPeers, same] using mem
  refine ⟨h, noNew h ?_⟩
  simp only [graftable, Bool.and_eq_true, decide_eq_true_eq, fixed] at live ⊢
  exact ⟨live.1, Nat.le_trans mono live.2⟩

private def stableForm (p : GossipsubParameters) (standing : PeerId → Standing)
    (r : RouterState) : Prop :=
  r.mesh = r.topics.map (fun t => (t, peersOf r.mesh t)) ∧
    ∀ t ∈ r.topics, (peersOf r.mesh t).Nodup ∧
      (∀ q ∈ peersOf r.mesh t, (standing q).negative = false) ∧
      (peersOf r.mesh t).length ≤ p.D_high

private theorem twoSteps {x y : Select} {i j : Rank} {a b : Nat}
    -- The mesh parameters are ordered and outbound quota fits `D`.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    -- Both peer selectors are lawful.
    (one : x.Lawful) (two : y.Lawful)
    -- Eligibility does not widen between the two heartbeats.
    (clock : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing b s t q = true → graftable standing a s t q = true) :
    -- After two heartbeats, the router is in stable form and each joined mesh is settled.
    let r := (heartbeat p c x i standing a s).1
    let u := (heartbeat p c y j standing b r).1
    -- The resulting router state has canonical, non-negative, bounded meshes.
    stableForm p standing u ∧
      -- Each joined topic mesh is the pruned first-heartbeat mesh and has no unfilled deficit.
      ∀ t ∈ s.topics,
        let old := peersOf r.mesh t
        let next := peersOf u.mesh t
        next = compact p c y j s.outbound old ∧
          -- The second mesh is a subset of the first.
          next ⊆ old ∧
          -- Oversized meshes are trimmed to `D`.
          (p.D_high < old.length → next.length = p.D) ∧
          -- Every peer eligible at the first heartbeat sees exhausted deficits.
          ready p c s.outbound (pool standing a s t) next := by
  intro r u
  have info (t : String) (joined : t ∈ s.topics) :
      let old := peersOf r.mesh t
      let next := peersOf u.mesh t
      next = compact p c y j s.outbound old ∧ next.length ≤ p.D_high ∧
        next ⊆ old ∧ (p.D_high < old.length → next.length = p.D) ∧
        ready p c s.outbound (pool standing a s t) next := by
    intro old next
    have distinct : old.Nodup := heartbeat_mesh_nodup p c x i standing a s one t
    have good : ∀ q ∈ old, (standing q).negative = false :=
      fun _ h => heartbeat_no_negative p c x i standing a s one h
    have avail : ∀ q, pool standing b r t q → pool standing a s t q :=
      fun q => eligibleBefore rfl rfl (later p c x i standing a s t q) (clock t joined q)
    have prev : ready p c s.outbound (pool standing a s t) old := by
      rw [show old = _ from readMesh p c x i standing a s joined]
      exact firstReady low high fits one
    have step : next = compact p c y j s.outbound old :=
      (readMesh p c y j standing b r joined).trans
        (hold low high fits two j distinct good avail prev)
    obtain ⟨ok, bound, sub, count⟩ := compactFacts low high fits two j distinct prev
    rw [step]
    exact ⟨rfl, bound, sub, count, ok⟩
  refine ⟨⟨canonical p c y j standing b r, fun t h => ?_⟩, fun t h => ?_⟩
  · exact ⟨heartbeat_mesh_nodup p c y j standing b r two t,
      fun _ mem => heartbeat_no_negative p c y j standing b r two mem, (info t h).2.1⟩
  · exact ⟨(info t h).1, (info t h).2.2⟩

private theorem announcements {u : PeerId × Control}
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

private theorem silent (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (rank : Rank) (standing : PeerId → Standing) (now : Nat) (s : RouterState)
    (unchanged : (heartbeat p c sel rank standing now s).1.mesh = s.mesh) :
    let res := heartbeat p c sel rank standing now s
    res.1.backoff = s.backoff ∧ res.2.events = [] ∧
      ∀ u ∈ res.2.control, u.2.graft = [] ∧ u.2.prune = [] := by
  let changes := (heartbeat p c sel rank standing now s).1.mesh.map fun (t, new) =>
    (t, new.filter (· ∉ peersOf s.mesh t), (peersOf s.mesh t).filter (· ∉ new))
  have empty : ∀ x ∈ changes, x.2.1 = [] ∧ x.2.2 = [] := by
    intro x mem
    obtain ⟨_, hm, rfl⟩ := List.mem_map.mp mem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    have same := (readMesh p c sel rank standing now s ht).symm
    rw [unchanged] at same
    have none : (peersOf s.mesh t).filter (· ∉ peersOf s.mesh t) = [] :=
      List.filter_eq_nil_iff.mpr fun _ h no => (of_decide_eq_true no) h
    dsimp only
    rw [same]
    exact ⟨none, none⟩
  intro res
  refine ⟨?_, ?_, ?_⟩
  · exact foldl_inv changes (· = s.backoff) _ (fun b x mem h => by
      dsimp only
      rw [(empty x mem).2, List.foldl_nil]
      exact h) rfl
  · apply List.append_eq_nil_iff.mpr
    exact ⟨List.flatMap_eq_nil_iff.mpr (fun x h => by simp only [(empty x h).1, List.map_nil]),
      List.flatMap_eq_nil_iff.mpr (fun x h => by simp only [(empty x h).2, List.map_nil])⟩
  · intro u mem
    rcases List.mem_append.mp mem with msgs | gossip
    · rcases List.mem_append.mp msgs with sent | sent
      · obtain ⟨x, hx, hu⟩ := List.mem_flatMap.mp sent
        simp [(empty x hx).1] at hu
      · obtain ⟨x, hx, hu⟩ := List.mem_flatMap.mp sent
        simp [(empty x hx).2] at hu
    · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp gossip
      exact announcements hu

private def filled (p : GossipsubParameters) (c : ClientChoices)
    (standing : PeerId → Standing) (s : RouterState) (now : Nat) : Prop :=
  ∀ t ∈ s.topics,
    ready p c s.outbound (pool standing now s t) (peersOf s.mesh t)

private theorem unchanged (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high)
    (fits : c.dOut ≤ p.D) (law : sel.Lawful) (form : stableForm p standing s)
    (sat : filled p c standing s now) :
    (heartbeat p c sel rank standing now s).1.mesh = s.mesh := by
  refine Eq.trans ?_ form.1.symm
  refine List.map_congr_left (l := s.topics)
    (f := fun t => (t, meshAfter p c sel rank standing now s t)) ?_
  intro t mem
  obtain ⟨nd, pos, bound⟩ := form.2 t mem
  refine congrArg (t, ·) ?_
  exact (hold low high fits law rank nd pos (fun _ h => h) (sat t mem)).trans
    (ite_eq_right (Nat.not_lt.mpr bound))

private theorem noGraft (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high)
    (fits : c.dOut ≤ p.D) (law : sel.Lawful)
    (none : ∀ t q, (q, ScoreEvent.graft t) ∉ (heartbeat p c sel rank standing now s).2.events) :
    filled p c standing s now := by
  intro t joined q go absent
  let next := peersOf (heartbeat p c sel rank standing now s).1.mesh t
  have sub : next ⊆ peersOf s.mesh t := by
    intro r mem
    apply Classical.byContradiction
    intro missing
    exact none t r (heartbeat_graft_event p c sel rank standing now s mem missing)
  have ok : ready p c s.outbound (pool standing now s t) next := by
    rw [show next = _ from readMesh p c sel rank standing now s joined]
    exact firstReady low high fits law
  obtain ⟨a, b⟩ := ok q go (fun h => absent (sub h))
  have nd : next.Nodup := heartbeat_mesh_nodup p c sel rank standing now s law t
  refine ⟨Nat.le_trans a (nd.length_le_of_subset sub), fun h => ?_⟩
  refine Nat.le_trans (b h) (List.Nodup.length_le_of_subset (nd.filter _) ?_)
  intro r mem
  exact List.mem_filter.mpr ⟨sub (List.mem_filter.mp mem).1, (List.mem_filter.mp mem).2⟩

private def sameView (u s : RouterState) : Prop :=
  u.mesh = s.mesh ∧ u.backoff = s.backoff ∧ u.topics = s.topics ∧
    u.peerTopics = s.peerTopics ∧ u.outbound = s.outbound ∧ u.explicit = s.explicit

private theorem forms {u : RouterState} (eq : sameView u s) (form : stableForm p standing s) :
    stableForm p standing u := by
  simp only [stableForm, eq.1, eq.2.2.1]
  exact form

private theorem filledIff {u : RouterState} (eq : sameView u s) (p : GossipsubParameters)
    (c : ClientChoices) (standing : PeerId → Standing) (now : Nat) :
    filled p c standing u now ↔ filled p c standing s now := by
  obtain ⟨mesh, back, topics, peers, out, expl⟩ := eq
  simp only [filled, ready, pool, topicPeers, graftable, mesh, back, topics, peers, out, expl]

/-- One heartbeat invocation carrying its peer selector, peer ranking and timestamp. -/
structure HeartbeatStep where
  /-- The peer selection function for the heartbeat. -/
  select : Select
  /-- The peer ranking function for the heartbeat. -/
  rank : Rank
  /-- The timestamp at which the heartbeat runs. -/
  now : Nat

/-- Every graftable peer outside a joined topic mesh sees full low and outbound mesh quotas. -/
def MeshDeficitsExhausted (p : GossipsubParameters) (c : ClientChoices)
    (standing : PeerId → Standing) (s : RouterState) (now : Nat) : Prop :=
  ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t, graftable standing now s t q = true →
    q ∉ peersOf s.mesh t →
      p.D_low ≤ (peersOf s.mesh t).length ∧
        (q ∈ s.outbound → c.dOut ≤ ((peersOf s.mesh t).filter (· ∈ s.outbound)).length)

private theorem filled_iff_meshDeficitsExhausted (p : GossipsubParameters) (c : ClientChoices)
    (standing : PeerId → Standing) (s : RouterState) (now : Nat) :
    filled p c standing s now ↔ MeshDeficitsExhausted p c standing s now := by
  constructor
  · intro h t ht q hq live absent
    exact h t ht q ⟨hq, live⟩ absent
  · intro h t ht q hq absent
    exact h t ht q hq.1 hq.2 absent

private theorem run (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (form : stableForm p standing s) (steps : List HeartbeatStep)
    (good : ∀ step ∈ steps, step.select.Lawful ∧ filled p c standing s step.now) :
    sameView (steps.foldl (fun r step =>
      (heartbeat p c step.select step.rank standing step.now r).1) s) s := by
  refine foldl_inv steps (sameView · s) _ ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro r step mem prev
  obtain ⟨law, sat⟩ := good step mem
  have mesh := unchanged (rank := step.rank) low high fits law (forms prev form)
    ((filledIff prev p c standing _).mpr sat)
  have back := (silent p c step.select step.rank standing step.now r mesh).1
  exact ⟨mesh.trans prev.1, back.trans prev.2.1, prev.2.2⟩

private theorem endStep {u : RouterState}
    -- The mesh parameters are ordered and outbound quota fits `D`.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    -- The state matches a settled router view and uses a lawful selector.
    (form : stableForm p standing s) (eq : sameView u s) (law : sel.Lawful) :
    -- On a settled view, no GRAFT fires iff deficits are exhausted, leaving the state unchanged.
    let res := heartbeat p c sel rank standing now u
    -- No GRAFT event is emitted exactly when all deficits are exhausted.
    ((∀ t q, (q, ScoreEvent.graft t) ∉ res.2.events) ↔ filled p c standing s now) ∧
      -- When deficits are exhausted, mesh, backoff, events, and control messages are quiet.
      (filled p c standing s now →
        res.1.mesh = s.mesh ∧ res.1.backoff = s.backoff ∧ res.2.events = [] ∧
          ∀ m ∈ res.2.control, m.2.graft = [] ∧ m.2.prune = []) := by
  intro res
  have keep : filled p c standing s now →
      res.1.mesh = s.mesh ∧ res.1.backoff = s.backoff ∧ res.2.events = [] ∧
        ∀ m ∈ res.2.control, m.2.graft = [] ∧ m.2.prune = [] := by
    intro ok
    have fixed := unchanged (rank := rank) low high fits law (forms eq form)
      ((filledIff eq p c standing now).mpr ok)
    obtain ⟨back, rest⟩ := silent p c sel rank standing now u fixed
    exact ⟨fixed.trans eq.1, back.trans eq.2.1, rest⟩
  refine ⟨⟨fun h => (filledIff eq p c standing now).mp
    (noGraft low high fits law h), fun h _ _ => ?_⟩, keep⟩
  rw [(keep h).2.2.1]
  simp

/-- After two heartbeats with non-widening eligibility, each joined mesh is a subset. -/
theorem twoHeartbeats_mesh_subset (p : GossipsubParameters) (c : ClientChoices)
    -- The mesh parameters are ordered and outbound quota fits the target size.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing) (x y : Select) (i j : Rank)
    -- Both peer selectors are lawful.
    (one : x.Lawful) (two : y.Lawful) (a b : Nat)
    -- No peer becomes newly graftable between the first and second heartbeat.
    (clock : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing b s t q = true → graftable standing a s t q = true)
    -- The topic is joined.
    {t : String} (joined : t ∈ s.topics) :
    -- The second heartbeat keeps a subset of the first heartbeat mesh.
    peersOf (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1.mesh t ⊆
      peersOf (heartbeat p c x i standing a s).1.mesh t :=
  ((twoSteps (i := i) (j := j) low high fits one two clock).2 t joined).2.1

/-- After two heartbeats with non-widening eligibility, each joined mesh has at most `D_high`. -/
theorem twoHeartbeats_mesh_length_le (p : GossipsubParameters) (c : ClientChoices)
    -- The mesh parameters are ordered and outbound quota fits the target size.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing) (x y : Select) (i j : Rank)
    -- Both peer selectors are lawful.
    (one : x.Lawful) (two : y.Lawful) (a b : Nat)
    -- No peer becomes newly graftable between the first and second heartbeat.
    (clock : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing b s t q = true → graftable standing a s t q = true)
    -- The topic is joined.
    {t : String} (joined : t ∈ s.topics) :
    -- The second heartbeat leaves at most `D_high` peers in the topic mesh.
    (peersOf (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1.mesh t).length ≤
      p.D_high :=
  ((twoSteps (i := i) (j := j) low high fits one two clock).1.2 t joined).2.2

/-- The second heartbeat keeps a joined mesh unchanged exactly when it already fits `D_high`. -/
theorem twoHeartbeats_mesh_eq_iff (p : GossipsubParameters) (c : ClientChoices)
    -- The mesh parameters are ordered and outbound quota fits the target size.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing) (x y : Select) (i j : Rank)
    -- Both peer selectors are lawful.
    (one : x.Lawful) (two : y.Lawful) (a b : Nat)
    -- No peer becomes newly graftable between the first and second heartbeat.
    (clock : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing b s t q = true → graftable standing a s t q = true)
    -- The topic is joined.
    {t : String} (joined : t ∈ s.topics) :
    -- The mesh is unchanged exactly when its size after the first heartbeat is at most `D_high`.
    peersOf (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1.mesh t =
        peersOf (heartbeat p c x i standing a s).1.mesh t ↔
      (peersOf (heartbeat p c x i standing a s).1.mesh t).length ≤ p.D_high := by
  obtain ⟨form, facts⟩ := twoSteps (i := i) (j := j) low high fits one two clock
  obtain ⟨step, -, -, -⟩ := facts t joined
  have bound := (form.2 t joined).2.2
  exact ⟨fun eq => eq ▸ bound, fun within => step.trans (ite_eq_right (Nat.not_lt.mpr within))⟩

/-- When the first heartbeat leaves more than `D_high` peers, the second trims it to `D`. -/
theorem twoHeartbeats_mesh_eq_keepPeers (p : GossipsubParameters) (c : ClientChoices)
    -- The mesh parameters are ordered and outbound quota fits the target size.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing) (x y : Select) (i j : Rank)
    -- Both peer selectors are lawful.
    (one : x.Lawful) (two : y.Lawful) (a b : Nat)
    -- No peer becomes newly graftable between the first and second heartbeat.
    (clock : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing b s t q = true → graftable standing a s t q = true)
    -- The topic is joined.
    {t : String} (joined : t ∈ s.topics)
    -- The first heartbeat left the topic mesh above `D_high`.
    (over : p.D_high < (peersOf (heartbeat p c x i standing a s).1.mesh t).length) :
    -- The second heartbeat trims it via `keepPeers` to size `D`.
    peersOf (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1.mesh t =
        keepPeers p c y j s.outbound (peersOf (heartbeat p c x i standing a s).1.mesh t) ∧
      (peersOf (heartbeat p c y j standing b
        (heartbeat p c x i standing a s).1).1.mesh t).length = p.D := by
  obtain ⟨step, -, size, -⟩ := (twoSteps (i := i) (j := j) low high fits one two clock).2 t joined
  exact ⟨step.trans (ite_eq_left over), size over⟩

/-- After two heartbeats, deficits are exhausted at any time no wider than the first heartbeat. -/
theorem twoHeartbeats_meshDeficitsExhausted (p : GossipsubParameters) (c : ClientChoices)
    -- The mesh parameters are ordered and outbound quota fits the target size.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing) (x y : Select) (i j : Rank)
    -- Both peer selectors are lawful.
    (one : x.Lawful) (two : y.Lawful) (a b : Nat)
    -- No peer becomes newly graftable between the first and second heartbeat.
    (clock : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing b s t q = true → graftable standing a s t q = true)
    (now : Nat)
    -- Every peer eligible on `s` at `now` was already eligible at the first heartbeat.
    (valid : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing now s t q = true → graftable standing a s t q = true) :
    -- No graftable peer can fill a low or outbound mesh deficit at `now`.
    MeshDeficitsExhausted p c standing
      (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1 now := by
  let r := (heartbeat p c x i standing a s).1
  let u := (heartbeat p c y j standing b r).1
  obtain ⟨-, facts⟩ := twoSteps (i := i) (j := j) low high fits one two clock
  intro t joined q mem live absent
  have mono := Nat.le_trans (later p c x i standing a s t q) (later p c y j standing b r t q)
  have start := eligibleBefore (s := s) (r := u) (now := now) rfl rfl mono
    (valid t joined q) ⟨mem, live⟩
  exact (facts t joined).2.2.2 q start absent

/-- After two settled heartbeats, a later heartbeat emits no GRAFT event iff deficits stay met. -/
theorem heartbeat_noGraft_iff_of_twoHeartbeats (p : GossipsubParameters) (c : ClientChoices)
    -- The mesh parameters are ordered and outbound quota fits the target size.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing) (x y : Select) (i j : Rank)
    -- Both initial peer selectors are lawful.
    (one : x.Lawful) (two : y.Lawful) (a b : Nat)
    -- No peer becomes newly graftable between the first and second heartbeat.
    (clock : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing b s t q = true → graftable standing a s t q = true)
    (steps : List HeartbeatStep)
    -- Every intermediate heartbeat is lawful and runs at an exhausted timestamp.
    (good : ∀ step ∈ steps, step.select.Lawful ∧
      MeshDeficitsExhausted p c standing
        (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1 step.now)
    -- The next heartbeat uses a lawful selector at time `now`.
    (sel : Select) (rank : Rank) (now : Nat) (law : sel.Lawful) :
    -- The next heartbeat emits no GRAFT score event iff deficits remain exhausted at `now`.
    let settled := (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1
    let state := steps.foldl (fun st step =>
      (heartbeat p c step.select step.rank standing step.now st).1) settled
    (∀ t q, (q, ScoreEvent.graft t) ∉ (heartbeat p c sel rank standing now state).2.events) ↔
      MeshDeficitsExhausted p c standing settled now := by
  intro settled state
  obtain ⟨form, -⟩ := twoSteps (i := i) (j := j) low high fits one two clock
  have same : sameView state settled := run low high fits form steps fun step mem =>
    ⟨(good step mem).1, (filled_iff_meshDeficitsExhausted p c standing settled step.now).mpr
      (good step mem).2⟩
  rw [← filled_iff_meshDeficitsExhausted]
  exact (endStep (rank := rank) (now := now) low high fits form same law).1

/-- After two settled heartbeats, a later heartbeat at an exhausted time changes nothing. -/
theorem heartbeat_unchanged_of_twoHeartbeats (p : GossipsubParameters) (c : ClientChoices)
    -- The mesh parameters are ordered and outbound quota fits the target size.
    (low : p.D_low ≤ p.D) (high : p.D ≤ p.D_high) (fits : c.dOut ≤ p.D)
    (s : RouterState) (standing : PeerId → Standing) (x y : Select) (i j : Rank)
    -- Both initial peer selectors are lawful.
    (one : x.Lawful) (two : y.Lawful) (a b : Nat)
    -- No peer becomes newly graftable between the first and second heartbeat.
    (clock : ∀ t ∈ s.topics, ∀ q ∈ topicPeers s t,
      graftable standing b s t q = true → graftable standing a s t q = true)
    (steps : List HeartbeatStep)
    -- Every intermediate heartbeat is lawful and runs at an exhausted timestamp.
    (good : ∀ step ∈ steps, step.select.Lawful ∧
      MeshDeficitsExhausted p c standing
        (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1 step.now)
    -- The next heartbeat uses a lawful selector at an exhausted timestamp `now`.
    (sel : Select) (rank : Rank) (now : Nat) (law : sel.Lawful)
    (exhausted : MeshDeficitsExhausted p c standing
      (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1 now) :
    -- Mesh and backoff stay fixed, no score events fire, and no control message grafts or prunes.
    let settled := (heartbeat p c y j standing b (heartbeat p c x i standing a s).1).1
    let state := steps.foldl (fun st step =>
      (heartbeat p c step.select step.rank standing step.now st).1) settled
    let res := heartbeat p c sel rank standing now state
    res.1.mesh = settled.mesh ∧
      res.1.backoff = settled.backoff ∧
      res.2.events = [] ∧
      ∀ msg ∈ res.2.control, msg.2.graft = [] ∧ msg.2.prune = [] := by
  intro settled state res
  obtain ⟨form, -⟩ := twoSteps (i := i) (j := j) low high fits one two clock
  have same : sameView state settled := run low high fits form steps fun step mem =>
    ⟨(good step mem).1, (filled_iff_meshDeficitsExhausted p c standing settled step.now).mpr
      (good step mem).2⟩
  exact (endStep (rank := rank) (now := now) low high fits form same law).2
    ((filled_iff_meshDeficitsExhausted p c standing settled now).mpr exhausted)

end EthLib.Networking.Proofs.Gossip.Heartbeat
