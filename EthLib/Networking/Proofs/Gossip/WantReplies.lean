module

public import EthLib.Networking.Proofs.Gossip.Router

/-!
# Proofs: ordered IWANT replies and answer quotas for an incoming RPC

An incoming RPC determines its deliveries, cache, IWANT answers, and answer counters.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.WantReplies

open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Router
open EthLib.Networking.Proofs.Gossip.Cache

private theorem filterMap_same {α β : Type} {f g : α → Option β} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem prefix_snoc {α β : Type} (f : List α → α → Option β) (xs : List α) (a : α) :
    (xs ++ [a]).zipIdx.filterMap (fun x => f ((xs ++ [a]).take x.2) x.1) =
      xs.zipIdx.filterMap (fun x => f (xs.take x.2) x.1) ++ (f xs a).toList := by
  rw [List.zipIdx_append, List.filterMap_append]
  congr 1
  · apply filterMap_same
    rintro ⟨b, i⟩ hi
    obtain ⟨_, h, _⟩ := List.mem_zipIdx hi
    dsimp only
    rw [List.take_append_of_le_length (by omega : i ≤ xs.length)]
  · simp only [Nat.zero_add, List.zipIdx_cons, List.filterMap_cons,
      List.take_append_of_le_length (Nat.le_refl xs.length), List.take_length]
    cases f xs a <;> rfl

private def replies (cache : MessageCache) (src : PeerId) (limit : Nat)
    (old : MessageId → Nat) (ids : List MessageId) : List (PeerId × Message) :=
  ids.zipIdx.filterMap fun x =>
    if old x.1 + (ids.take x.2).count x.1 < limit then
      (cache.get x.1).map (src, ·)
    else none

private theorem snoc (cache : MessageCache) (src : PeerId) (limit : Nat)
    (old : MessageId → Nat) (ids : List MessageId) (a : MessageId) :
    replies cache src limit old (ids ++ [a]) = replies cache src limit old ids ++
      (if old a + ids.count a < limit then ((cache.get a).map (src, ·)).toList else []) := by
  have h := prefix_snoc (fun prev id =>
    if old id + prev.count id < limit then (cache.get id).map (src, ·) else none) ids a
  rw [replies, h]
  by_cases ok : old a + ids.count a < limit <;> simp only [ok, ↓reduceIte] <;> rfl

private def after (cache : MessageCache) (limit : Nat) (old : MessageId → Nat)
    (ids : List MessageId) (id : MessageId) : Nat :=
  old id + if (cache.get id).isSome then min (limit - old id) (ids.count id) else 0

private theorem fits (cache : MessageCache) (limit : Nat) (old : MessageId → Nat)
    (ids : List MessageId) (id : MessageId) (m : Message) (hit : cache.get id = some m) :
    after cache limit old ids id < limit ↔ old id + ids.count id < limit := by
  simp only [after, hit, Option.isSome_some, ↓reduceIte]
  omega

private theorem run (c : ClientChoices) (src : PeerId) (s : RouterState)
    (k : GossipCounts) (o : RouterOutput) (ids : List MessageId) :
    -- Answering ids preserves delivered publications and updates answers and counters.
    let old := fun id => countOf k.answered (src, id)
    let r := ids.foldl (answerId c src s) (k, o)
    r.2.delivered = o.delivered ∧
    r.2.answers = o.answers ++ replies s.mcache src c.gossipRetransmission old ids ∧
    ∀ id, countOf r.1.answered (src, id) = after s.mcache c.gossipRetransmission old ids id := by
  intro old
  rw [← List.reverse_reverse ids]
  generalize ids.reverse = rev
  induction rev with
  | nil =>
    refine ⟨rfl, by simp [replies], fun id => ?_⟩
    simp [after, old]
  | cons a rev ih =>
    rw [List.reverse_cons, List.foldl_append, snoc]
    generalize hx : rev.reverse.foldl (answerId c src s) (k, o) = acc at ih ⊢
    obtain ⟨k', o'⟩ := acc
    obtain ⟨sent, answers, counted⟩ := ih
    dsimp only at sent answers counted
    have other (b : MessageId) (h : b ≠ a) :
        countOf k'.answered (src, b) =
          after s.mcache c.gossipRetransmission old (rev.reverse ++ [a]) b := by
      rw [counted]
      simp [after, List.count_append, Ne.symm h]
    simp only [List.foldl_cons, List.foldl_nil, answerId]
    cases hit : s.mcache.get a with
    | none =>
      refine ⟨sent, by simp [answers], fun id => ?_⟩
      by_cases h : id = a
      · subst id
        rw [counted]
        simp [after, hit]
      · exact other id h
    | some m =>
      dsimp only
      have elig := fits s.mcache c.gossipRetransmission old rev.reverse a m hit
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
            simp only [after, hit, Option.isSome_some, ↓reduceIte, List.count_append,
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
          simp only [after, hit, Option.isSome_some, ↓reduceIte, List.count_append,
            List.count_singleton_self]
          omega
        · exact other id h

private def known (s : RouterState) (msgId : Message → MessageId) (now ttl : Nat)
    (xs : List Message) (id : MessageId) : Bool :=
  s.seen.contains now ttl id ||
    (decide (0 < ttl) && xs.any fun m => decide (m.topic ∈ s.topics ∧ id = msgId m))

private theorem known_snoc (s : RouterState) (msgId : Message → MessageId) (now ttl : Nat)
    (xs : List Message) (m : Message) (id : MessageId) :
    known s msgId now ttl (xs ++ [m]) id = true ↔
      known s msgId now ttl xs id = true ∨ (m.topic ∈ s.topics ∧ id = msgId m ∧ 0 < ttl) := by
  simp only [known, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases t : 0 < ttl <;> simp [t, or_assoc]

private def deliver (s : RouterState) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now ttl : Nat) (xs : List Message) (m : Message) :
    Option Message :=
  if m.topic ∉ s.topics ∨ known s msgId now ttl xs (msgId m) then none
  else if validate m = .accept then some m else none

private def deliveries (s : RouterState) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now ttl : Nat) (xs : List Message) :=
  xs.zipIdx.filterMap fun x => deliver s msgId validate now ttl (xs.take x.2) x.1

private theorem deliveries_snoc (s : RouterState) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now ttl : Nat) (xs : List Message) (m : Message) :
    deliveries s msgId validate now ttl (xs ++ [m]) =
      deliveries s msgId validate now ttl xs ++ (deliver s msgId validate now ttl xs m).toList :=
  prefix_snoc (deliver s msgId validate now ttl) xs m

private theorem publications (p : GossipsubParameters) (c : ClientChoices)
    (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (s : RouterState)
    (xs : List Message) :
    -- Processing publications updates seen, delivered messages, and mcache from the initial state.
    let r := xs.foldl (receiveMessage p c msgId validate now src) (s, {})
    let sent := deliveries s msgId validate now (p.seen_ttl * 1000) xs
    r.1.topics = s.topics ∧
    (∀ id, r.1.seen.contains now (p.seen_ttl * 1000) id = true ↔
      known s msgId now (p.seen_ttl * 1000) xs id = true) ∧
    r.2.delivered = sent ∧
    r.1.mcache = sent.foldl (fun cache m => cache.put (msgId m) m) s.mcache := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = rev
  induction rev with
  | nil => simp [known, deliveries]
  | cons m rev ih =>
    rw [List.reverse_cons, List.foldl_append]
    generalize rev.reverse.foldl (receiveMessage p c msgId validate now src) (s, {}) = a at ih ⊢
    obtain ⟨x, out⟩ := a
    obtain ⟨topics, seen, sent, cache⟩ := ih
    dsimp only at topics seen sent cache
    have skip : (m.topic ∉ x.topics ∨ x.seen.contains now (p.seen_ttl * 1000) (msgId m)) ↔
        (m.topic ∉ s.topics ∨ known s msgId now (p.seen_ttl * 1000) rev.reverse (msgId m)) := by
      rw [topics, seen]
    simp only [List.foldl_cons, List.foldl_nil, receiveMessage, deliveries_snoc, deliver]
    by_cases old : m.topic ∉ s.topics ∨ known s msgId now (p.seen_ttl * 1000) rev.reverse (msgId m)
    · simp only [ite_eq_left (skip.mpr old), ite_eq_left old, Option.toList_none, List.append_nil]
      refine ⟨topics, fun id => ?_, sent, cache⟩
      rw [seen, known_snoc]
      apply (or_iff_left_of_imp ?_).symm
      rintro ⟨inTopic, rfl, _⟩
      exact old.resolve_left (fun outside => outside inTopic)
    · have joined : m.topic ∈ s.topics := Classical.byContradiction (fun h => old (.inl h))
      have updated (id : MessageId) :
          (x.seen.insert now (msgId m)).contains now (p.seen_ttl * 1000) id = true ↔
            known s msgId now (p.seen_ttl * 1000) (rev.reverse ++ [m]) id = true := by
        rw [contains_insert_eq, seen, known_snoc]
        simp [joined]
      simp only [ite_eq_right (mt skip.mp old), ite_eq_right old]
      cases validate m <;>
        simp only [reduceCtorEq, ↓reduceIte, Option.toList_none, Option.toList_some,
          List.append_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, sent, cache] <;>
        exact ⟨topics, updated, by trivial, by trivial⟩

private theorem before_wants (p : GossipsubParameters) (c : ClientChoices)
    (backoffMs pruneBackoffMs : Nat) (negative : Bool)
    (msgId : Message → MessageId) (validate : Message → ValidationResult)
    (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState) :
    -- Subscriptions, publications, grafts, and prunes keep explicit peers and answer counts.
    let joined := { s with
      peerTopics := rpc.subscriptions.foldl (applySubscription src) s.peerTopics
      peerPartial := rpc.subscriptions.foldl (applyPartial src) s.peerPartial }
    let sent := rpc.publish.foldl (receiveMessage p c msgId validate now src) (joined, {})
    let graft := rpc.control.graft.foldl
      (receiveGraft p c.pruneBackoffS backoffMs now src negative) sent
    let ready := (rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (graft.1, [])).1
    let ms := deliveries s msgId validate now (p.seen_ttl * 1000) rpc.publish
    ready.explicit = s.explicit ∧ ready.counts.answered = s.counts.answered ∧
      graft.2.answers = [] ∧ graft.2.delivered = ms ∧
      ready.mcache = ms.foldl (fun cache m => cache.put (msgId m) m) s.mcache := by
  intro joined sent graft ready ms
  let kept := fun a : RouterState × RouterOutput =>
    a.1.explicit = s.explicit ∧ a.1.counts.answered = s.counts.answered ∧ a.2.answers = []
  have hs : kept sent := by
    apply foldl_inv rpc.publish kept _ _ (show kept (joined, {}) from ⟨rfl, rfl, rfl⟩)
    rintro ⟨x, o⟩ m _ h
    unfold receiveMessage
    dsimp only
    split
    · exact h
    · cases validate m <;> exact h
  let same := fun a : RouterState × RouterOutput =>
    kept a ∧ a.2.delivered = sent.2.delivered ∧ a.1.mcache = sent.1.mcache
  have hg : same graft := by
    apply foldl_inv rpc.control.graft same _ _ (show same sent from ⟨hs, rfl, rfl⟩)
    rintro ⟨x, o⟩ g _ h
    unfold receiveGraft
    dsimp only
    repeat' first | exact h | split
  have pr : ready.explicit = s.explicit ∧ ready.counts.answered = s.counts.answered ∧
      ready.mcache = graft.1.mcache := by
    apply foldl_inv rpc.control.prune (fun a : RouterState × List (PeerId × ScoreEvent) =>
      a.1.explicit = s.explicit ∧ a.1.counts.answered = s.counts.answered ∧
        a.1.mcache = graft.1.mcache)
      (receivePrune pruneBackoffMs now src) _ (b := (graft.1, [])) ⟨hg.1.1, hg.1.2.1, rfl⟩
    rintro ⟨x, e⟩ q _ h
    unfold receivePrune
    dsimp only
    split <;> exact h
  have payload := (publications p c msgId validate now src joined rpc.publish).2.2
  exact ⟨pr.1, pr.2.1, hg.1.2.2, hg.2.1.trans payload.1,
    pr.2.2.trans (hg.2.2.trans payload.2)⟩

private theorem announce (p : GossipsubParameters) (c : ClientChoices)
    (now : Nat) (src : PeerId) (s : RouterState) (o : RouterOutput) (offers : List IHave) :
    let a := offers.foldl (receiveIHave p c now src s) (s.counts, o)
    a.1.answered = s.counts.answered ∧ a.2.answers = o.answers ∧ a.2.delivered = o.delivered := by
  apply foldl_inv offers (fun a : GossipCounts × RouterOutput =>
    a.1.answered = s.counts.answered ∧ a.2.answers = o.answers ∧ a.2.delivered = o.delivered)
    (receiveIHave p c now src s) _ (b := (s.counts, o)) ⟨rfl, rfl, rfl⟩
  rintro ⟨k, out⟩ ih _ h
  unfold receiveIHave
  dsimp only
  split
  · exact h
  · split
    · exact h
    · cases (wantedIds s.seen now (p.seen_ttl * 1000) ih.messageIds).take
        (c.maxIHaveLength - countOf k.requested src) <;> exact h

private theorem finish (c : ClientChoices) (now : Nat) (src : PeerId)
    (ds : List IDontWant) (s : RouterState) :
    (receiveIDontWants c now src ds s).mcache = s.mcache ∧
    (receiveIDontWants c now src ds s).counts.answered = s.counts.answered := by
  unfold receiveIDontWants
  dsimp only
  cases ds.take (c.maxIDontWantMessages - countOf s.counts.idontwants src) <;> exact ⟨rfl, rfl⟩

private def requests (ctrl : Control) : List MessageId :=
  ctrl.iwant.flatMap fun w => (w.messageIds.filterMap MessageId.ofBytes?).eraseDups

private theorem controls (p : GossipsubParameters) (c : ClientChoices)
    (now : Nat) (src : PeerId) (s : RouterState) (o : RouterOutput)
    -- No answers were queued before control messages.
    (empty : o.answers = []) (ctrl : Control) :
    -- Control messages answer each deduplicated IWANT request against one shared quota per ID.
    let start := ctrl.ihave.foldl (receiveIHave p c now src s) (s.counts, o)
    let r := ctrl.iwant.foldl (receiveIWant c src s) start
    let old := fun id => countOf s.counts.answered (src, id)
    r.2.delivered = o.delivered ∧
    r.2.answers = replies s.mcache src c.gossipRetransmission old (requests ctrl) ∧
      ∀ id, countOf r.1.answered (src, id) =
        after s.mcache c.gossipRetransmission old (requests ctrl) id := by
  have held := announce p c now src s o ctrl.ihave
  generalize ctrl.ihave.foldl (receiveIHave p c now src s) (s.counts, o) = a at held ⊢
  obtain ⟨k, out⟩ := a
  obtain ⟨counts, previous, sent⟩ := held
  dsimp only at counts previous sent
  have h := run c src s k out (requests ctrl)
  dsimp only at h
  rw [sent, counts, previous, empty, List.nil_append] at h
  unfold requests at h
  rw [List.foldl_flatMap] at h
  exact h

variable (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
  (standing : PeerId → Standing) (msgId : Message → MessageId)
  (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc) (s : RouterState)

private theorem received :
    -- Receiving an RPC computes deliveries, mcache, answers, and sender counters directly.
    let ms := if (standing src).belowGraylist ∧ src ∉ s.explicit then []
      else deliveries s msgId validate now (p.seen_ttl * 1000) rpc.publish
    let ids := if ((standing src).belowGraylist = true ∧ src ∉ s.explicit) ∨
        ((standing src).belowGossip = true ∧ src ∉ s.explicit) then [] else requests rpc.control
    let r := receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
    let old := fun id => countOf s.counts.answered (src, id)
    r.2.delivered = ms ∧
    r.1.mcache = ms.foldl (fun cache m => cache.put (msgId m) m) s.mcache ∧
    r.2.answers = replies r.1.mcache src c.gossipRetransmission old ids ∧
      ∀ id, countOf r.1.counts.answered (src, id) =
        after r.1.mcache c.gossipRetransmission old ids id := by
  by_cases gray : (standing src).belowGraylist = true ∧ src ∉ s.explicit
  · simp [receiveRpc_graylist p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      gray.1 gray.2, gray, replies, after]
  have h := before_wants p c backoffMs pruneBackoffMs (standing src).negative msgId validate
    now src rpc s
  dsimp only at h
  simp only [receiveRpc, gray, false_or, ite_false]
  generalize List.foldl (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative)
    _ rpc.control.graft = graft at h ⊢
  generalize List.foldl (receivePrune pruneBackoffMs now src) (graft.1, []) rpc.control.prune =
    pruned at h ⊢
  obtain ⟨peers, counts, empty, sent, cache⟩ := h
  have cacheEq (x : RouterState) := (finish c now src rpc.control.idontwant x).1
  have countsEq (x : RouterState) := (finish c now src rpc.control.idontwant x).2
  simp only [cacheEq, countsEq, peers]
  by_cases stop : (standing src).belowGossip = true ∧ src ∉ s.explicit
  · simp [stop, empty, counts, sent, cache, replies, after]
  · have ans := controls p c now src pruned.1 graft.2 empty rpc.control
    dsimp only at ans
    simp only [ite_eq_right stop]
    simp only [counts, sent] at ans
    exact ⟨ans.1, cache, ans.2⟩

/-- An incoming RPC determines its deliveries, cache, IWANT replies, and answer counters.

Each delivered publication enters the cache before IWANT requests spend the per-ID quota. -/
theorem receiveRpc_replies :
    -- Graylist and gossip thresholds gate publications and IWANT processing.
    let ordinary := decide (src ∉ s.explicit)
    let gray := (standing src).belowGraylist && ordinary
    let quiet := (standing src).belowGossip && ordinary
    let ttl := p.seen_ttl * 1000
    -- Delivered publications depend only on the initial seen cache and earlier publications.
    let ms := if gray then []
      else rpc.publish.zipIdx.filterMap fun x =>
        let m := x.1
        let seen := s.seen.contains now ttl (msgId m) ||
          (decide (0 < ttl) && (rpc.publish.take x.2).any fun prev =>
            decide (prev.topic ∈ s.topics ∧ msgId m = msgId prev))
        if m.topic ∉ s.topics ∨ seen then none
        else if validate m = .accept then some m else none
    let cache := ms.foldl (fun acc m => acc.put (msgId m) m) s.mcache
    -- Each IWANT drops invalid IDs and removes its own duplicates.
    let ids := if gray || quiet then []
      else rpc.control.iwant.flatMap fun w =>
        (w.messageIds.filterMap MessageId.ofBytes?).eraseDups
    let r := receiveRpc p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
    let answered := fun (st : RouterState) (q : PeerId) (id : MessageId) =>
      countOf st.counts.answered (q, id)
    let old := answered s src
    let occurrences := fun (xs : List MessageId) (id : MessageId) => xs.count id
    -- Delivered messages, updated cache, ordered answers, and sender/other answer counters match.
    r.2.delivered = ms ∧ r.1.mcache = cache ∧
    r.2.answers = ids.zipIdx.filterMap (fun x =>
      if old x.1 + occurrences (ids.take x.2) x.1 < c.gossipRetransmission then
        (cache.get x.1).map (src, ·)
      else none) ∧
    (∀ id, answered r.1 src id = old id +
      if (cache.get id).isSome then min (c.gossipRetransmission - old id) (occurrences ids id)
      else 0) ∧
    ∀ q, q ≠ src → ∀ id, answered r.1 q id = answered s q id := by
  have gray : ((standing src).belowGraylist && decide (src ∉ s.explicit)) = true ↔
      (standing src).belowGraylist = true ∧ src ∉ s.explicit := by simp
  have quiet : ((standing src).belowGossip && decide (src ∉ s.explicit)) = true ↔
      (standing src).belowGossip = true ∧ src ∉ s.explicit := by simp
  have blocked : (((standing src).belowGraylist && decide (src ∉ s.explicit)) ||
      ((standing src).belowGossip && decide (src ∉ s.explicit))) = true ↔
      ((standing src).belowGraylist = true ∧ src ∉ s.explicit) ∨
      ((standing src).belowGossip = true ∧ src ∉ s.explicit) := by
    rw [Bool.or_eq_true, gray, quiet]
  dsimp only
  simp only [blocked, gray]
  have h := received p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
  obtain ⟨delivered, cache, answers, counts⟩ := h
  rw [cache] at answers counts
  exact ⟨delivered, cache, answers, counts, fun _ hq =>
    (receiveRpc_counts_other p c backoffMs pruneBackoffMs standing msgId validate now src rpc s
      hq).2.2⟩

end EthLib.Networking.Proofs.Gossip.WantReplies
