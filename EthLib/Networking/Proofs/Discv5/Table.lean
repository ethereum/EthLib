module

public import EthLib.Networking.Discv5.Table
public import EthLib.Networking.Proofs.Discv5.Identity

/-!
# `Networking.Proofs.Discv5.Table`

Properties of the discv5 node table: where a node goes, and what an insertion or eviction does.
-/

@[expose] public section

namespace EthLib.Networking.Discv5

open EthLib.Networking.Proofs.Discv5.Identity

/-- A bucket with room after the removal of a node ID adds the node at the tail. -/
private theorem Bucket.insert_of_lt {b : Bucket} {e : Entry}
    (h : (b.entries.filter (·.id != e.id)).length < K_BUCKET_SIZE) :
    ∃ b', b.insert e = .updated b' ∧ b'.entries = b.entries.filter (·.id != e.id) ++
      [{ e with verified :=
        (b.entries.find? (·.id == e.id)).any (·.verified) || e.verified }] := by
  unfold Bucket.insert
  dsimp only
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i h'
    exact absurd h h'

/-- A bucket without room after the removal of a node ID gives back the head of the rest. -/
private theorem Bucket.insert_of_not_lt {b : Bucket} {e : Entry}
    (h : ¬ (b.entries.filter (·.id != e.id)).length < K_BUCKET_SIZE) :
    ∃ oldest, b.insert e = .full oldest ∧
      (b.entries.filter (·.id != e.id)).head? = some oldest := by
  unfold Bucket.insert
  dsimp only
  split
  · rename_i h'
    exact absurd h' h
  · exact ⟨_, rfl, List.head?_eq_some_head _⟩

/-- An entry of a bucket after an insertion has the new ID, or was in the bucket. -/
private theorem Bucket.mem_of_insert {b b' : Bucket} {e x : Entry} (h : b.insert e = .updated b')
    (hx : x ∈ b'.entries) : x.id = e.id ∨ x ∈ b.entries := by
  by_cases hlt : (b.entries.filter (·.id != e.id)).length < K_BUCKET_SIZE
  · obtain ⟨c, hc, hce⟩ := Bucket.insert_of_lt (b := b) (e := e) hlt
    rw [hc] at h
    cases h
    rw [hce] at hx
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
    rcases hx with ⟨hm, _⟩ | rfl
    · exact Or.inr hm
    · exact Or.inl rfl
  · obtain ⟨o, ho, _⟩ := Bucket.insert_of_not_lt (b := b) (e := e) hlt
    rw [ho] at h
    cases h

/-- An entry of a bucket after an eviction has the new ID, or was in the bucket. -/
private theorem Bucket.mem_of_evict {b : Bucket} {dead : NodeId} {e x : Entry}
    (hx : x ∈ (b.evict dead e).entries) : x.id = e.id ∨ x ∈ b.entries := by
  unfold Bucket.evict at hx
  dsimp only at hx
  rcases hres : (b.remove dead).insert e with b' | o
  · rw [hres] at hx
    rcases Bucket.mem_of_insert hres hx with hid | hm
    · exact Or.inl hid
    · exact Or.inr (List.mem_of_mem_filter hm)
  · rw [hres] at hx
    exact Or.inr (List.mem_of_mem_filter hx)

/-- Filtering a list of entries keeps the IDs apart, if they were. -/
private theorem nodup_map_id_filter {l : List Entry} (p : Entry → Bool)
    (nodup : (l.map (·.id)).Nodup) : ((l.filter p).map (·.id)).Nodup :=
  nodup.sublist ((List.filter_sublist).map _)

/-- With distinct IDs, the entry of an ID is the one that the search finds. -/
private theorem find_eq_some_of_mem {l : List Entry} {e old : Entry}
    (nodup : (l.map (·.id)).Nodup) (member : old ∈ l) (same : old.id = e.id) :
    l.find? (·.id == e.id) = some old := by
  have hsome : (l.find? (·.id == e.id)).isSome := by
    rw [List.find?_isSome]
    exact ⟨old, member, by simpa using same⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  have hid := List.find?_some hx
  have hmem := List.mem_of_find?_eq_some hx
  rw [hx]
  have hid' : x.id = e.id := by simpa using hid
  have := List.inj_on_of_nodup_map nodup hmem member (hid'.trans same.symm)
  rw [this]

/-- With distinct IDs, removing the entries of an ID erases the one entry. -/
private theorem filter_eq_erase_of_mem {l : List Entry} {e old : Entry}
    (nodup : (l.map (·.id)).Nodup) (member : old ∈ l) (same : old.id = e.id) :
    l.filter (·.id != e.id) = l.erase old := by
  rw [(nodup.of_map _).erase_eq_filter]
  apply List.filter_congr
  intro x hx
  by_cases hxo : x = old
  · rw [hxo, ← same]
    simp
  · have : x.id ≠ old.id := fun h => hxo (List.inj_on_of_nodup_map nodup hx member h)
    rw [← same]
    have h1 : (x.id != old.id) = true := by simpa using this
    have h2 : (x != old) = true := by simpa using hxo
    rw [h1, h2]

/-- A node ID has no bucket exactly when it is the own ID. -/
theorem bucketIndex_eq_none_iff {self id : NodeId} : bucketIndex self id = none ↔ id = self := by
  have hle := logDistance_le self id
  have h0 := logDistance_eq_zero_iff (a := self) (b := id)
  unfold bucketIndex
  by_cases hd : 0 < logDistance self id ∧ logDistance self id ≤ BUCKET_COUNT
  · simp only [hd, and_self, dite_true, reduceCtorEq, false_iff]
    rintro rfl
    exact absurd (h0.mpr rfl) (by omega)
  · simp only [hd, dite_false, true_iff]
    exact (h0.mp (by simp only [BUCKET_COUNT] at hd; omega)).symm

/-- A node ID goes to bucket `i` exactly when it is at logarithmic distance `i + 1`. -/
theorem bucketIndex_eq_some_iff {self id : NodeId} {i : Fin BUCKET_COUNT} :
    bucketIndex self id = some i ↔ logDistance self id = i.val + 1 := by
  have hle := logDistance_le self id
  have hi := i.isLt
  simp only [BUCKET_COUNT] at hi
  unfold bucketIndex
  by_cases hd : 0 < logDistance self id ∧ logDistance self id ≤ BUCKET_COUNT
  · simp only [hd, and_self, dite_true, Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [hd, dite_false, reduceCtorEq, false_iff]
    simp only [BUCKET_COUNT] at hd
    omega

/-- A bucket asks to revalidate an entry exactly when it is full without the node.

The entry is then the least recently seen one, at the head. -/
theorem Bucket.insert_eq_full_iff {b : Bucket} {e oldest : Entry} :
    -- The insertion asks to revalidate `oldest` exactly when the three facts below hold.
    b.insert e = .full oldest ↔
      -- No entry of the bucket has the ID of the new node.
      (∀ x ∈ b.entries, x.id ≠ e.id) ∧
      -- The bucket holds 16 entries.
      b.entries.length = K_BUCKET_SIZE ∧
      -- The entry to revalidate is the first one.
      b.entries.head? = some oldest := by
  constructor
  · intro h
    by_cases hlt : (b.entries.filter (·.id != e.id)).length < K_BUCKET_SIZE
    · obtain ⟨c, hc, _⟩ := Bucket.insert_of_lt (b := b) (e := e) hlt
      rw [hc] at h
      cases h
    · obtain ⟨o, ho, hhead⟩ := Bucket.insert_of_not_lt (b := b) (e := e) hlt
      rw [ho] at h
      cases h
      have hb := b.length_le
      have := List.length_filter_le (fun x => x.id != e.id) b.entries
      have heq : (b.entries.filter (·.id != e.id)).length = b.entries.length := by
        omega
      have hall := List.length_filter_eq_length_iff.mp heq
      rw [List.filter_eq_self.mpr hall] at hhead
      exact ⟨fun x hx => by simpa using hall x hx, by omega,
        hhead⟩
  · rintro ⟨absent, hlen, hhead⟩
    have hf : b.entries.filter (·.id != e.id) = b.entries :=
      List.filter_eq_self.mpr (by simpa using absent)
    have hnlt : ¬ (b.entries.filter (·.id != e.id)).length < K_BUCKET_SIZE := by
      rw [hf, hlen]
      exact Nat.lt_irrefl _
    obtain ⟨o, ho, hhead'⟩ := Bucket.insert_of_not_lt (b := b) (e := e) hnlt
    rw [hf, hhead] at hhead'
    cases hhead'
    exact ho

/-- A new node enters a bucket with room at the tail. -/
theorem Bucket.entries_insert_of_forall_ne {b : Bucket} {e : Entry}
    (absent : ∀ x ∈ b.entries, x.id ≠ e.id) (room : b.entries.length < K_BUCKET_SIZE) :
    ∃ b', b.insert e = .updated b' ∧ b'.entries = b.entries ++ [e] := by
  have hf : b.entries.filter (·.id != e.id) = b.entries :=
    List.filter_eq_self.mpr (by simpa using absent)
  have hp : b.entries.find? (·.id == e.id) = none :=
    List.find?_eq_none.mpr (by simpa using absent)
  obtain ⟨b', hb, hent⟩ := Bucket.insert_of_lt (b := b) (e := e) (by rwa [hf])
  exact ⟨b', hb, by simp [hent, hf, hp]⟩

/-- A node seen again moves to the tail, with the record seen last and the flag it ever had. -/
theorem Bucket.entries_insert_of_mem {b : Bucket} {e old : Entry}
    -- No two entries of the bucket have the same ID.
    (nodup : (b.entries.map (·.id)).Nodup)
    -- The entry `old` of the bucket has the ID of the node.
    (member : old ∈ b.entries) (same : old.id = e.id) :
    -- The insertion adds the node.
    ∃ b', b.insert e = .updated b' ∧
      -- The entry `old` leaves its place, and the node goes to the tail, verified if `old` was.
      b'.entries = b.entries.erase old ++ [{ e with verified := old.verified || e.verified }] := by
  have hf := filter_eq_erase_of_mem nodup member same
  have hlt : (b.entries.filter (·.id != e.id)).length < K_BUCKET_SIZE := by
    have := List.length_filter_lt_length_iff_exists.mpr
      (⟨old, member, by simp [same]⟩ : ∃ x ∈ b.entries, ¬ (x.id != e.id) = true)
    have := b.length_le
    omega
  obtain ⟨b', hb, hent⟩ := Bucket.insert_of_lt (b := b) (e := e) hlt
  refine ⟨b', hb, ?_⟩
  rw [hent, hf, find_eq_some_of_mem nodup member same]
  rfl

/-- After an insertion, no two entries of a bucket have the same ID, if none had before. -/
theorem Bucket.nodup_of_insert_eq_updated {b b' : Bucket} {e : Entry}
    (nodup : (b.entries.map (·.id)).Nodup) (h : b.insert e = .updated b') :
    (b'.entries.map (·.id)).Nodup := by
  by_cases hlt : (b.entries.filter (·.id != e.id)).length < K_BUCKET_SIZE
  · obtain ⟨c, hc, hce⟩ := Bucket.insert_of_lt (b := b) (e := e) hlt
    rw [hc] at h
    cases h
    rw [hce, List.map_append, List.nodup_append]
    refine ⟨nodup_map_id_filter _ nodup, by simp, ?_⟩
    intro a ha a' ha' hEq
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha'
    subst ha'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have := (List.mem_filter.mp hx).2
    simp at this hEq
    exact this hEq
  · obtain ⟨o, ho, _⟩ := Bucket.insert_of_not_lt (b := b) (e := e) hlt
    rw [ho] at h
    cases h

/-- When a dead node of a bucket is evicted, it leaves, and a new node goes to the tail. -/
theorem Bucket.entries_evict_of_mem {b : Bucket} {dead e : Entry}
    -- No two entries of the bucket have the same ID.
    (nodup : (b.entries.map (·.id)).Nodup)
    -- The dead node is an entry of the bucket.
    (member : dead ∈ b.entries)
    -- No entry of the bucket has the ID of the new node.
    (absent : ∀ x ∈ b.entries, x.id ≠ e.id) :
    -- The dead node leaves its place, and the new node goes to the tail.
    (b.evict dead.id e).entries = b.entries.erase dead ++ [e] := by
  have hf : (b.remove dead.id).entries = b.entries.erase dead :=
    filter_eq_erase_of_mem nodup member rfl
  have habs : ∀ x ∈ (b.remove dead.id).entries, x.id ≠ e.id := fun x hx =>
    absent x (List.mem_of_mem_filter hx)
  have hlt : (b.remove dead.id).entries.length < K_BUCKET_SIZE := by
    have := List.length_filter_lt_length_iff_exists.mpr
      (⟨dead, member, by simp⟩ : ∃ x ∈ b.entries, ¬ (x.id != dead.id) = true)
    have := b.length_le
    simp only [Bucket.remove]
    omega
  obtain ⟨b', hb, hent⟩ := Bucket.entries_insert_of_forall_ne habs hlt
  unfold Bucket.evict
  dsimp only
  rw [hb]
  simp only
  rw [hent, hf]

/-- The eviction of the entry that a full bucket asks to revalidate drops the head.

The new node then goes to the tail, as when the least recently seen node does not answer. -/
theorem Bucket.entries_evict_of_insert_eq_full {b : Bucket} {e oldest : Entry}
    (nodup : (b.entries.map (·.id)).Nodup) (h : b.insert e = .full oldest) :
    (b.evict oldest.id e).entries = b.entries.tail ++ [e] := by
  obtain ⟨absent, -, head⟩ := Bucket.insert_eq_full_iff.mp h
  -- The entry to revalidate is the head of the bucket.
  obtain ⟨rest, hrest⟩ : ∃ rest, b.entries = oldest :: rest := by
    cases hb : b.entries with
    | nil => simp [hb] at head
    | cons x rest =>
      simp only [hb, List.head?_cons, Option.some.injEq] at head
      exact ⟨rest, by rw [head]⟩
  have member : oldest ∈ b.entries := by simp [hrest]
  rw [Bucket.entries_evict_of_mem nodup member absent, hrest]
  simp

/-- After an eviction, no two entries of a bucket have the same ID, if none had before. -/
theorem Bucket.nodup_evict {b : Bucket} (dead : NodeId) (e : Entry)
    (nodup : (b.entries.map (·.id)).Nodup) : ((b.evict dead e).entries.map (·.id)).Nodup := by
  have hrest : (((b.remove dead).entries).map (·.id)).Nodup := nodup_map_id_filter _ nodup
  unfold Bucket.evict
  dsimp only
  rcases hres : (b.remove dead).insert e with b' | o
  · exact Bucket.nodup_of_insert_eq_updated hrest hres
  · exact hrest

/-- An insertion keeps every node in the bucket of its distance. -/
theorem Table.bucketIndex_of_mem_insert {t t' : Table} {e : Entry}
    -- Every entry of bucket `i` of the table has bucket index `i`.
    (placed : ∀ i, ∀ x ∈ t.buckets[i].entries, bucketIndex t.self x.id = some i)
    -- The node is seen, which gives the table `t'`.
    (h : t.insert e = .updated t') :
    -- Every entry of bucket `i` of `t'` has bucket index `i`.
    ∀ i, ∀ x ∈ t'.buckets[i].entries, bucketIndex t'.self x.id = some i := by
  intro j x hx
  unfold Table.insert at h
  split at h
  · cases h
    exact placed j x hx
  · rename_i i hi
    rcases hres : t.buckets[i].insert e with b' | o
    · rw [hres] at h
      simp only [InsertResult.map, InsertResult.updated.injEq] at h
      subst h
      simp only [Fin.getElem_fin, Vector.getElem_set] at hx
      split at hx
      · rename_i hij
        obtain rfl := Fin.ext hij
        rcases Bucket.mem_of_insert hres hx with hid | hm
        · rw [hid]; exact hi
        · exact placed _ x hm
      · exact placed j x hx
    · rw [hres] at h
      cases h

/-- An eviction keeps every node in the bucket of its distance. -/
theorem Table.bucketIndex_of_mem_evict {t : Table} (dead : NodeId) (e : Entry)
    -- Every entry of bucket `i` of the table has bucket index `i`.
    (placed : ∀ i, ∀ x ∈ t.buckets[i].entries, bucketIndex t.self x.id = some i) :
    -- The same holds after the eviction.
    ∀ i, ∀ x ∈ (t.evict dead e).buckets[i].entries,
      bucketIndex (t.evict dead e).self x.id = some i := by
  intro j x hx
  unfold Table.evict at hx ⊢
  split at hx
  · exact placed j x hx
  · rename_i i hi
    simp only [Fin.getElem_fin, Vector.getElem_set] at hx
    split at hx
    · rename_i hij
      obtain rfl := Fin.ext hij
      rcases Bucket.mem_of_evict hx with hid | hm
      · rw [hid]; exact hi
      · exact placed _ x hm
    · exact placed j x hx

end EthLib.Networking.Discv5
