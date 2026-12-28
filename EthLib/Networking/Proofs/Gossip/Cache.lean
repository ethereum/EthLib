module

public import EthLib.Base.Proofs.Bytes
public import EthLib.Networking.Gossip.Cache

/-!
# Proofs: the gossipsub caches

Lookups and gossip of the message cache, answers of the seen cache, and the bytes of a message ID.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Cache

open EthLib.Networking.Gossip

/-- After one shift or more, the windows are empty ones, then the old ones, cut to the length. -/
private theorem windows_iterate (c : MessageCache) {len : Nat} (hlen : 0 < len) (k : Nat) :
    (Nat.repeat (fun (c : MessageCache) => c.shift len) (k + 1) c).windows =
      (List.replicate (k + 1) [] ++ c.windows).take len := by
  induction k with
  | zero => simp [Nat.repeat, MessageCache.shift]
  | succ k ih =>
    rw [Nat.repeat, MessageCache.shift]
    simp only [ih]
    cases len with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ (n := k + 1), List.cons_append]
      simp [List.take_succ_cons, List.take_take]

/-- After some shifts, the count of shifts has grown by as many. -/
private theorem shifts_iterate (c : MessageCache) (len k : Nat) :
    (Nat.repeat (fun (c : MessageCache) => c.shift len) k c).shifts = c.shifts + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (Nat.repeat (fun (c : MessageCache) => c.shift len) k c).shifts + 1 = c.shifts + (k + 1)
    rw [ih]
    omega

/-- After some shifts, the cache holds a message put into window `n` iff its window is recent. -/
private theorem messages_iterate (c : MessageCache) (len k : Nat) (id : MessageId) :
    (Nat.repeat (fun (c : MessageCache) => c.shift len) k c).messages[id]? =
      (c.messages[id]?).filter fun e => k = 0 ∨ c.shifts + k < e.2 + len := by
  induction k with
  | zero => cases h : c.messages[id]? <;> simp [Nat.repeat, h, Option.filter_some]
  | succ k ih =>
    rw [Nat.repeat, MessageCache.shift]
    simp only [Std.ExtTreeMap.getElem?_filter', ih, shifts_iterate]
    cases c.messages[id]? with
    | none => rfl
    | some e =>
      by_cases h : c.shifts + (k + 1) < e.2 + len
      · have : k = 0 ∨ c.shifts + k < e.2 + len := Or.inr (by omega)
        simp [Option.filter_some, this, h, Nat.add_assoc]
      · have h' : ¬ (c.shifts + k + 1 < e.2 + len) := by omega
        by_cases h0 : k = 0 ∨ c.shifts + k < e.2 + len <;> simp [Option.filter_some, h0, h, h']

/-- Cutting to a count then flattening drops the empty leading windows. -/
private theorem flatten_take_replicate {α : Type} (W : List (List α)) (k n : Nat) :
    ((List.replicate k [] ++ W).take n).flatten = (W.take (n - k)).flatten := by
  rw [List.take_append]
  simp [List.take_replicate]

/-- Every entry of a prefix of the windows is an entry of the windows. -/
private theorem mem_flatten_take {α : Type} {L : List (List α)} {n : Nat} {p : α}
    (h : p ∈ (L.take n).flatten) : p ∈ L.flatten := by
  obtain ⟨w, hw, hp⟩ := List.mem_flatten.mp h
  exact List.mem_flatten.mpr ⟨w, List.mem_of_mem_take hw, hp⟩

/-- A put makes the current window start with the new ID. -/
private theorem put_windows (cache : MessageCache) (id : MessageId) (m : Message) :
    ∃ (w : List (MessageId × String)) (older : List (List (MessageId × String))),
      (cache.put id m).windows = ((id, m.topic) :: w) :: older := by
  unfold MessageCache.put
  cases cache.windows with
  | nil => exact ⟨[], [], rfl⟩
  | cons w older => exact ⟨w, older, rfl⟩

/-- A put adds the new ID in front of the IDs of the windows. -/
private theorem put_flatten (cache : MessageCache) (id : MessageId) (m : Message) :
    (cache.put id m).windows.flatten = (id, m.topic) :: cache.windows.flatten := by
  unfold MessageCache.put
  cases cache.windows with
  | nil => rfl
  | cons w older => simp

/-- After some shifts, the newest windows hold the IDs of the newest old windows. -/
private theorem flatten_take_iterate (c : MessageCache) {len : Nat} (hlen : 0 < len) (k n : Nat) :
    ∃ N, ((Nat.repeat (fun (c : MessageCache) => c.shift len) k c).windows.take n).flatten =
        (c.windows.take (N - k)).flatten ∧ (k < N ↔ k < n ∧ k < len) := by
  cases k with
  | zero => exact ⟨n, by simp [Nat.repeat], by omega⟩
  | succ j =>
    refine ⟨min n len, ?_, by omega⟩
    rw [windows_iterate c hlen, List.take_take, flatten_take_replicate]

/-- A message put into the cache is found by its ID. -/
theorem get_put (cache : MessageCache) (id : MessageId) (m : Message) :
    (cache.put id m).get id = some m := by
  simp [MessageCache.put, MessageCache.get]

/-- A put changes the message under its own ID only. -/
theorem get_put_of_ne (cache : MessageCache) {id id' : MessageId} (m : Message)
    (h : id' ≠ id) : (cache.put id m).get id' = cache.get id' := by
  have hc : compare id id' ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
  simp [MessageCache.put, MessageCache.get, Std.ExtTreeMap.getElem?_insert, hc]

/-- A shift adds no message. -/
theorem get_of_get_shift {cache : MessageCache} {len : Nat} {id : MessageId} {m : Message}
    (h : (cache.shift len).get id = some m) : cache.get id = some m := by
  simp only [MessageCache.shift, MessageCache.get, Std.ExtTreeMap.getElem?_filter',
    Option.map_eq_some_iff, Option.filter_eq_some_iff] at h ⊢
  obtain ⟨e, ⟨he, -⟩, hm⟩ := h
  exact ⟨e, he, hm⟩

/-- After a put and some shifts, the message is found iff fewer shifts than the history length ran.

The history length is at least one window. -/
theorem get_shift_iterate (cache : MessageCache) (id : MessageId) (m : Message) {len : Nat}
    (hlen : 0 < len) (k : Nat) :
    (Nat.repeat (fun (c : MessageCache) => c.shift len) k (cache.put id m)).get id =
      if k < len then some m else none := by
  unfold MessageCache.get
  rw [messages_iterate]
  simp only [MessageCache.put, Std.ExtTreeMap.getElem?_insert_self, Option.filter_some]
  by_cases hk : k < len
  · simp [hk]
  · have hk0 : k ≠ 0 := by omega
    simp [hk, hk0]

/-- After a put and some shifts, the ID is told of in gossip iff fewer shifts ran than either count.

The counts are the gossip count and the history length.

Its topic must match too, and the windows must not hold the ID before the put.

The history length is at least one window. -/
theorem gossipIds_shift_iterate (cache : MessageCache) (id : MessageId) (m : Message)
    {len : Nat} (hlen : 0 < len) (gossip k : Nat) (topic : String)
    (hfresh : ∀ e ∈ cache.windows.flatten, e.1 ≠ id) :
    id ∈ (Nat.repeat (fun (c : MessageCache) => c.shift len) k (cache.put id m)).gossipIds
      gossip topic ↔
      k < gossip ∧ k < len ∧ m.topic = topic := by
  obtain ⟨N, hN, hiff⟩ := flatten_take_iterate (cache.put id m) hlen k gossip
  have hsub : ∀ q ∈ ((cache.put id m).windows.take (N - k)).flatten,
      q = (id, m.topic) ∨ q ∈ cache.windows.flatten := by
    intro q hq
    have := mem_flatten_take hq
    rw [put_flatten] at this
    simpa using this
  have hget : ((Nat.repeat (fun (c : MessageCache) => c.shift len) k
      (cache.put id m)).messages[id]?).isSome = decide (k < len) := by
    have h2 := congrArg Option.isSome (get_shift_iterate cache id m hlen k)
    unfold MessageCache.get at h2
    rw [Option.isSome_map] at h2
    rw [h2]
    by_cases hk : k < len <;> simp [hk]
  obtain ⟨w, older, hW⟩ := put_windows cache id m
  unfold MessageCache.gossipIds
  rw [hN]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨hq, hqt, hqs⟩, hid⟩
    have hk : k < N := by
      refine Nat.lt_of_not_ge fun hk => ?_
      have h0 : N - k = 0 := by omega
      rw [h0] at hq
      simp at hq
    refine ⟨(hiff.mp hk).1, (hiff.mp hk).2, ?_⟩
    rcases hsub q hq with hqm | hc
    · rw [hqm] at hqt
      exact hqt
    · exact absurd hid (hfresh q hc)
  · rintro ⟨hk, hl, ht⟩
    have hk' : k < N := hiff.mpr ⟨hk, hl⟩
    obtain ⟨r, hr⟩ : ∃ r, N - k = r + 1 := ⟨N - k - 1, by omega⟩
    refine ⟨(id, m.topic), ⟨?_, ht, by rw [hget]; simpa using hl⟩, rfl⟩
    rw [hr, hW]
    simp

/-- Every ID told of in gossip is found in the cache. -/
theorem gossipIds_subset_get (cache : MessageCache) (gossip : Nat) (topic : String)
    {id : MessageId} (h : id ∈ cache.gossipIds gossip topic) : (cache.get id).isSome := by
  unfold MessageCache.gossipIds at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  have := (List.mem_filter.mp hq).2
  simp only [Bool.and_eq_true] at this
  simpa [MessageCache.get] using this.2

/-- The default cache is well formed. -/
theorem wellFormed_default : ({} : MessageCache).WellFormed := by
  intro p w hw e he
  cases p with
  | zero => simp at hw; subst hw; simp at he
  | succ p => simp at hw

/-- A put keeps the cache well formed. -/
theorem wellFormed_put {cache : MessageCache} (h : cache.WellFormed) (id : MessageId)
    (m : Message) : (cache.put id m).WellFormed := by
  intro p w hw e he
  have hnew : ∀ e : MessageId × String, e.1 = id →
      ∃ v, (cache.put id m).messages[e.1]? = some v ∧ (cache.put id m).shifts ≤ v.2 + p := by
    intro e he'
    exact ⟨(m, cache.shifts), by simp [MessageCache.put, he'], by simp [MessageCache.put]⟩
  have hold : ∀ e : MessageId × String, ∀ p', p' ≤ p →
      (∃ w', cache.windows[p']? = some w' ∧ e ∈ w') →
      ∃ v, (cache.put id m).messages[e.1]? = some v ∧ (cache.put id m).shifts ≤ v.2 + p := by
    rintro e p' hp ⟨w', hw', he'⟩
    by_cases hid : e.1 = id
    · exact hnew e hid
    · obtain ⟨v, hv, hs⟩ := h p' w' hw' e he'
      refine ⟨v, ?_, by simp only [MessageCache.put]; omega⟩
      have : compare id e.1 ≠ .eq := fun c => hid (Std.LawfulEqCmp.eq_of_compare c).symm
      simp [MessageCache.put, Std.ExtTreeMap.getElem?_insert, this, hv]
  unfold MessageCache.put at hw
  revert hw
  cases hc : cache.windows with
  | nil =>
    intro hw
    cases p with
    | zero =>
      simp at hw; subst hw
      simp at he; subst he
      exact hnew _ rfl
    | succ p => simp at hw
  | cons w0 older =>
    intro hw
    cases p with
    | zero =>
      simp at hw; subst hw
      rcases List.mem_cons.1 he with rfl | he
      · exact hnew _ rfl
      · exact hold e 0 (Nat.le_refl _) ⟨w0, by simp [hc], he⟩
    | succ p =>
      simp at hw
      exact hold e (p + 1) (Nat.le_refl _) ⟨w, by simp [hc, hw], he⟩

/-- A shift keeps the cache well formed. -/
theorem wellFormed_shift {cache : MessageCache} (h : cache.WellFormed) (len : Nat) :
    (cache.shift len).WellFormed := by
  intro p w hw e he
  simp only [MessageCache.shift] at hw ⊢
  rw [List.getElem?_take] at hw
  split at hw
  · rename_i hp
    cases p with
    | zero => simp at hw; subst hw; simp at he
    | succ p =>
      simp at hw
      obtain ⟨v, hv, hs⟩ := h p w hw e he
      refine ⟨v, ?_, by omega⟩
      rw [Std.ExtTreeMap.getElem?_filter', hv]
      simp
      omega
  · simp at hw

/-- In a well-formed cache, gossip tells of every ID of the topic in the gossip windows. -/
theorem gossipIds_of_wellFormed {cache : MessageCache} (h : cache.WellFormed) (gossip : Nat)
    (topic : String) :
    cache.gossipIds gossip topic =
      ((cache.windows.take gossip).flatten.filter (·.2 = topic)).map (·.1) := by
  unfold MessageCache.gossipIds
  congr 1
  apply List.filter_congr
  intro e he
  obtain ⟨w, hw, hew⟩ := List.mem_flatten.mp he
  obtain ⟨p, hp⟩ := List.getElem?_of_mem (List.mem_of_mem_take hw)
  obtain ⟨v, hv, -⟩ := h p w hp e hew
  simp [hv]

/-- The time of an ID after an insertion: the later of its time before and the insertion. -/
theorem times_insert (cache : SeenCache) (t : Nat) (id id' : MessageId) :
    (cache.insert t id).times[id']? =
      if id' = id then some (max ((cache.times[id]?).getD t) t) else cache.times[id']? := by
  unfold SeenCache.insert
  rw [Std.ExtTreeMap.getElem?_insert]
  by_cases h : id' = id
  · subst h; simp
  · have : compare id id' ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
    simp [h, this]

/-- An ID inserted at a time is seen at every time before its lifetime ends. -/
theorem contains_insert (cache : SeenCache) {t now ttlMs : Nat} (id : MessageId)
    (h : now < t + ttlMs) : (cache.insert t id).contains now ttlMs id = true := by
  simp only [SeenCache.contains, times_insert, ↓reduceIte, decide_eq_true_eq]
  omega

/-- An insertion keeps every answer of the cache. -/
theorem contains_insert_mono (cache : SeenCache) (t now ttlMs : Nat) (id id' : MessageId)
    (h : cache.contains now ttlMs id' = true) : (cache.insert t id).contains now ttlMs id' = true
    := by
  unfold SeenCache.contains at h ⊢
  rw [times_insert]
  by_cases he : id' = id
  · subst he
    cases hc : cache.times[id']? with
    | none => simp [hc] at h
    | some u => simp only [hc, decide_eq_true_eq] at h; simp; omega
  · simpa [he] using h

/-- An insertion holds the ID at its time. -/
theorem holds_insert (cache : SeenCache) (t : Nat) (id : MessageId) :
    (cache.insert t id).Holds id t :=
  ⟨max ((cache.times[id]?).getD t) t, by simp [times_insert], Nat.le_max_right _ _⟩

/-- An insertion keeps every ID that the cache holds, at its time or later. -/
theorem holds_insert_mono (cache : SeenCache) (t : Nat) (id id' : MessageId) {t' : Nat}
    (h : cache.Holds id' t') : (cache.insert t id).Holds id' t' := by
  obtain ⟨u, hu, hle⟩ := h
  by_cases he : id' = id
  · subst he
    exact ⟨max u t, by simp [times_insert, hu], by omega⟩
  · exact ⟨u, by simpa [times_insert, he] using hu, hle⟩

/-- An insertion answers as the cache before it, or as the new entry alone. -/
theorem contains_insert_eq (cache : SeenCache) (t now ttlMs : Nat) (id id' : MessageId) :
    (cache.insert t id).contains now ttlMs id' = true ↔
      cache.contains now ttlMs id' = true ∨ (id' = id ∧ now < t + ttlMs) := by
  unfold SeenCache.contains
  rw [times_insert]
  by_cases he : id' = id
  · subst he
    cases hc : cache.times[id']? with
    | none => simp
    | some u => simp; omega
  · simp [he]

/-- An ID held at a time is seen at every time before the lifetime from it ends. -/
theorem contains_of_holds (cache : SeenCache) {id : MessageId} {t now ttlMs : Nat}
    (h : cache.Holds id t) (ht : now < t + ttlMs) : cache.contains now ttlMs id = true := by
  obtain ⟨u, hu, hle⟩ := h
  simp only [SeenCache.contains, hu, decide_eq_true_eq]
  omega

/-- Expiry keeps every answer at the time it runs, for the same lifetime. -/
theorem contains_expire (cache : SeenCache) (now ttlMs : Nat) (id : MessageId) :
    (cache.expire now ttlMs).contains now ttlMs id = cache.contains now ttlMs id := by
  unfold SeenCache.contains SeenCache.expire
  rw [Std.ExtTreeMap.getElem?_filter']
  cases cache.times[id]? with
  | none => rfl
  | some t => by_cases h : now < t + ttlMs <;> simp [h, Option.filter_some]

/-- Expiry keeps the time of an ID exactly while it is younger than the lifetime. -/
theorem times_expire (cache : SeenCache) (now ttlMs : Nat) (id : MessageId) :
    (cache.expire now ttlMs).times[id]? = (cache.times[id]?).filter (now < · + ttlMs) := by
  unfold SeenCache.expire
  rw [Std.ExtTreeMap.getElem?_filter']

/-- Expiry keeps every ID held at a time younger than the lifetime. -/
theorem holds_expire (cache : SeenCache) {id : MessageId} {t now ttlMs : Nat}
    (h : cache.Holds id t) (ht : now < t + ttlMs) : (cache.expire now ttlMs).Holds id t := by
  obtain ⟨u, hu, hle⟩ := h
  refine ⟨u, ?_, hle⟩
  rw [times_expire, hu]
  simp only [Option.filter_some, decide_eq_true_eq]
  simp only [show now < u + ttlMs by omega, ↓reduceIte]

/-- Expiry removes an ID once the lifetime of its latest insertion has ended. -/
theorem expire_times (cache : SeenCache) {t now ttlMs : Nat} (id : MessageId)
    (ht : cache.times[id]? = some t) (h : t + ttlMs ≤ now) :
    (cache.expire now ttlMs).times[id]? = none := by
  unfold SeenCache.expire
  rw [Std.ExtTreeMap.getElem?_filter', ht]
  simp
  omega

/-- The bytes of a message ID read back as that ID. -/
theorem ofBytes?_toBytes (id : MessageId) : MessageId.ofBytes? id.toBytes = some id :=
  Base.exactBytes?_bytesOfVector id

/-- Bytes that read as a message ID are the bytes of that ID. -/
theorem toBytes_of_ofBytes? {bytes : ByteArray} {id : MessageId}
    (h : MessageId.ofBytes? bytes = some id) : id.toBytes = bytes :=
  Base.bytesOfVector_of_exactBytes? h

end EthLib.Networking.Proofs.Gossip.Cache
