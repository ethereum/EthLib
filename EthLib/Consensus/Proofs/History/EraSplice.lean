module

public import EthLib.Consensus.Proofs.History.Era
public import EthLib.Serialization.Proofs.E2store

/-!
# Proofs: splicing and partitioning era files

Concatenating accepted era files decodes to their groups with positions shifted by preceding sizes.

An accepted era file splits into independently decodable pieces exactly at nonempty group starts.
-/

@[expose] public section

namespace EthLib.Consensus.History

open EthLib.Base EthLib.Consensus EthLib.Serialization
open EthLib.Serialization.E2store (Record Index VERSION)

/-- Shift every recorded byte position in a group upward by `offset`. -/
def EraGroup.shiftUp {preset : Preset} (offset : Nat) (group : EraGroup preset) : EraGroup preset :=
  { group with
    versionAt := offset + group.versionAt
    blockIndex := group.blockIndex.map (fun i => (offset + i.1, i.2))
    stateIndex := (offset + group.stateIndex.1, group.stateIndex.2) }

/-- Shift every recorded byte position in a group downward by `offset`. -/
def EraGroup.shiftDown {preset : Preset} (offset : Nat) (group : EraGroup preset) :
    EraGroup preset :=
  { group with
    versionAt := group.versionAt - offset
    blockIndex := group.blockIndex.map (fun i => (i.1 - offset, i.2))
    stateIndex := (group.stateIndex.1 - offset, group.stateIndex.2) }

private def move (k : Nat) (r : Located) : Located := (k + r.1, r.2)
private def shift (k : Nat) (x : Nat × Int) : Nat × Int := (x.1, (k : Int) + x.2)
private def addIndex (k : Nat) (i : Nat × Index) : Nat × Index := (k + i.1, i.2)
private def rebase {p : Preset} (k : Nat) (g : EraGroup p) : EraGroup p :=
  { g with
    versionAt := k + g.versionAt
    blockIndex := g.blockIndex.map (addIndex k)
    stateIndex := addIndex k g.stateIndex }

-- Both empty-slot markers are stable, since the target and Version move together.
private theorem empty (k v i : Nat) (x : Int) :
    IsEmptyOffset (k + v) (k + i) x ↔ IsEmptyOffset v i x := by
  unfold IsEmptyOffset
  omega

private theorem slots (k v i : Nat) (idx : Index) :
    indexedSlots (k + v) (k + i) idx = (indexedSlots v i idx).map (shift k) := by
  unfold indexedSlots
  rw [List.map_filterMap]
  apply congrArg (fun f => idx.offsets.zipIdx.filterMap f)
  funext ⟨x,n⟩
  simp only [empty]
  split
  · rfl
  · simp only [Option.map_some, shift, Int.natCast_add, Int.add_assoc]

private theorem vacant {p : Preset} {f : Fork} (s : BeaconState p f) (k v i : Nat) (idx : Index) :
    checkEmptySlots s (k + v) (k + i) idx = checkEmptySlots s v i idx := by
  unfold checkEmptySlots
  congr 1
  funext ⟨x,n⟩
  simp only [empty]

private theorem points (k a b : Nat) (offsets : List Int) :
    offsets.map (fun x => ((k + a : Nat) : Int) + x) = [((k + b : Nat) : Int)] ↔
    offsets.map (fun x => (a : Int) + x) = [(b : Int)] := by
  cases offsets with
  | nil => simp
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      omega
    | cons y ys => simp

private theorem matched (k : Nat) (xs : List (Nat × Int)) (rs : List Located) :
    (matchBlocks (xs.map (shift k)) (rs.map (move k))).mapError EraError.code =
      (matchBlocks xs rs).mapError EraError.code := by
  induction xs generalizing rs with
  | nil => cases rs with
    | nil => rfl
    | cons r rs => cases r; rfl
  | cons x xs ih =>
    cases x with
    | mk slot pos =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      cases r with
      | mk start r =>
      have heq : ((k : Int) + pos = (k : Int) + (start : Int)) ↔ (pos = (start : Int)) := by omega
      simp only [List.map_cons, shift, move, matchBlocks, Int.natCast_add, heq]
      split
      · specialize ih rs
        cases a : matchBlocks (xs.map (shift k)) (rs.map (move k)) <;>
          cases b : matchBlocks xs rs <;>
          simp only [a, b, Except.mapError, Except.map, Except.ok.injEq, Except.error.injEq,
            reduceCtorEq] at ih ⊢
        · exact ih
        · subst ih; rfl
      · rfl
private theorem indices (k : Nat) (tail : List Located) :
    splitIndices (tail.map (move k)) = (splitIndices tail).map fun t =>
      (t.1.map (move k), t.2.1.map (move k), move k t.2.2) := by
  unfold splitIndices
  rw [← List.map_reverse]
  cases tail.reverse with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, move]
      split <;> rfl
    | cons y rs =>
      simp only [List.map_cons, move]
      split
      · rfl
      · split <;> simp only [Option.map_some, Option.map_none, List.map_reverse,
          List.map_cons, move]

private theorem findType (k : Nat) (xs : List Located) :
    (xs.map (move k)).find? (ERA_TYPES.contains ·.2.type) =
      (xs.find? (ERA_TYPES.contains ·.2.type)).map (move k) := by
  rw [List.find?_map]
  rfl

private theorem other (k : Nat) (xs : List Located) :
    (xs.map (move k)).map Prod.snd = xs.map Prod.snd := by
  rw [List.map_map]
  rfl

private theorem before (k : Nat) (g : List Located) :
    (g.map (move k)).takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK) =
      (g.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)).map (move k) := by
  rw [List.takeWhile_map]
  rfl

private theorem after (k : Nat) (g : List Located) :
    (g.map (move k)).dropWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK) =
      (g.dropWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)).map (move k) := by
  rw [List.dropWhile_map]
  rfl
-- At group scope, a result keeps its error code or relocates its positions and Version start.
private def agrees {p : Preset} (k v : Nat) (new old : Except EraError (EraGroup p)) : Prop :=
  new.mapError EraError.code = (old.map (rebase k)).mapError EraError.code ∧
  ∀ g, old = .ok g → g.versionAt = v

private theorem failure {p : Preset} {k v : Nat} {a b : EraError}
    (h : a.code = b.code) : agrees (p := p) k v (.error a) (.error b) :=
  ⟨congrArg (Except.error (α := EraGroup p)) h, fun _ he => nomatch he⟩

private theorem success {p : Preset} {k v : Nat} {a b : EraGroup p}
    (h : a = rebase k b) (hv : b.versionAt = v) :
    agrees k v (.ok a) (.ok b) := by
  subst a
  exact ⟨rfl, fun _ e => (Except.ok.inj e) ▸ hv⟩

private theorem read (p : Preset) (c : Config) (k v : Nat) (g : List Located) :
    agrees k v (readGroup p c (k + v) (g.map (move k))) (readGroup p c v g) := by
  unfold readGroup
  simp only [after, before]
  cases hd : g.dropWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK) with
  | nil => exact failure rfl
  | cons st tail =>
    by_cases ht : st.2.type = COMPRESSED_BEACON_STATE
    rotate_left
    · simp only [List.map_cons, move, ite_eq_right ht]
      exact failure rfl
    simp only [List.map_cons, move, ite_eq_left ht, indices]
    cases hi : splitIndices tail with
    | none => exact failure rfl
    | some triple =>
      obtain ⟨others, bi, si⟩ := triple
      simp only [Option.map_some, findType, other]
      cases ho : others.find? (ERA_TYPES.contains ·.2.type) with
      | some r => exact failure rfl
      | none =>
        simp only [Option.map_none]
        cases hsi : E2store.readIndex si.2.data with
        | error e => exact failure rfl
        | ok idx =>
          simp only [Except.mapError, ok_bind, points]
          by_cases hp : idx.offsets.map ((si.1 : Int) + ·) = [(st.1 : Int)]
          rotate_left
          · simp only [ite_eq_right hp]
            exact failure rfl
          simp only [ite_eq_left hp]
          cases hd : Networking.Snappy.decodeFrames st.2.data with
          | error e => exact failure rfl
          | ok bytes =>
            simp only [ok_bind]
            cases hs : Ssz.SszType.deserialize
              (BeaconState p (forkAtSlot p c idx.startingNumber)) bytes with
            | error e => exact failure rfl
            | ok state =>
              simp only [ok_bind]
              by_cases hr : state.slot.toNat = idx.startingNumber ∧
                  idx.startingNumber % p.SLOTS_PER_HISTORICAL_ROOT.toNat = 0
              rotate_left
              · simp only [ite_eq_right hr]
                exact failure rfl
              simp only [ite_eq_left hr]
              by_cases hv : state.forkVersions.currentVersion =
                  c.forkVersion (forkAtSlot p c idx.startingNumber)
              rotate_left
              · simp only [ite_eq_right hv]
                exact failure rfl
              simp only [ite_eq_left hv, List.isEmpty_map, Option.isNone_map]
              by_cases gen : idx.startingNumber / p.SLOTS_PER_HISTORICAL_ROOT.toNat = 0
              · simp only [ite_eq_left gen]
                split
                · exact success rfl rfl
                · exact failure rfl
              simp only [ite_eq_right gen]
              cases bi with
      | none => exact failure rfl
              | some br =>
                simp only [Option.map_some, move]
                cases hb : E2store.readIndex br.2.data with
                | error e => exact failure rfl
                | ok ix =>
                  simp only [ok_bind]
                  split
                  rotate_left
                  · exact failure rfl
                  simp only [slots, vacant]
                  have hm := matched k (indexedSlots v br.1 ix)
                    (g.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK))
                  cases x : matchBlocks ((indexedSlots v br.1 ix).map (shift k))
                      ((g.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)).map (move k)) <;>
                    cases y : matchBlocks (indexedSlots v br.1 ix)
                      (g.takeWhile (·.2.type == COMPRESSED_SIGNED_BEACON_BLOCK)) <;>
                    simp only [x, y, Except.mapError, Except.ok.injEq,
                      Except.error.injEq, reduceCtorEq] at hm
                  · exact failure hm
                  · rename_i left right
                    subst right
                    simp only [ok_bind]
                    cases left.mapM (fun t => readBlock p c state t.1 t.2) with
                    | error e => exact failure rfl
                    | ok blocks =>
                      simp only [ok_bind]
                      cases checkEmptySlots state v br.1 ix with
                      | error e => exact failure rfl
                      | ok result => cases result; exact success rfl rfl
          private def place (pos : Nat) (rs : List Record) : List Located :=
            (E2store.recordStarts pos rs).zip rs

          private def chunk (k : Nat) (x : Nat × List Located) :=
            (k + x.1, x.2.map (move k))

          private def chunks (rs : List Record) := groupsOf (place 0 rs)
private theorem placeCons (pos : Nat) (r : Record) (rs : List Record) :
    place pos (r :: rs) = (pos,r) :: place (pos + 8 + r.data.size) rs := by
  rw [place, E2store.recordStarts_cons, List.zip_cons_cons]
  rfl

private theorem placePlus (k pos : Nat) (rs : List Record) :
    place (k + pos) rs = (place pos rs).map (move k) := by
  induction rs generalizing pos with
  | nil => simp [place]
  | cons r rs ih =>
    rw [placeCons, placeCons, List.map_cons, ← ih]
    simp only [move, Nat.add_assoc]

private theorem placeBoth (xs ys : List Record) :
    place 0 (xs ++ ys) = place 0 xs ++ (place 0 ys).map (move (E2store.encodedSize xs)) := by
  rw [← placePlus, Nat.add_zero]
  unfold place
  rw [E2store.recordStarts_append, Nat.zero_add,
    List.zip_append (E2store.length_recordStarts _ _)]

private theorem chunkPlus (k : Nat) (xs : List Located) :
    groupsOf (xs.map (move k)) = (groupsOf xs).map (chunk k) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.map_cons, groupsOf_cons, groupsOf_cons, List.map_cons, List.takeWhile_map,
      List.dropWhile_map]
    have h := chunkPlus k (xs.dropWhile (·.2.type != VERSION))
    exact congrArg (List.cons (chunk k (x.1, xs.takeWhile (·.2.type != VERSION)))) h
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

private theorem stopAt (xs : List Located) (r : Located) (ys : List Located)
    (h : r.2.type = VERSION) :
    let test := fun x : Located => x.2.type != VERSION
    (xs ++ r :: ys).takeWhile test = xs.takeWhile test ∧
    (xs ++ r :: ys).dropWhile test = xs.dropWhile test ++ r :: ys := by
  induction xs with
  | nil => simp [h]
  | cons x xs ih =>
    dsimp only at ih ⊢
    simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons]
    split
    · rw [ih.1, ih.2]
      exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

private theorem chunksAppend (xs : List Located) (r : Located) (ys : List Located)
    (h : r.2.type = VERSION) :
    groupsOf (xs ++ r :: ys) = groupsOf xs ++ groupsOf (r :: ys) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.cons_append, groupsOf_cons, groupsOf_cons x xs, List.cons_append,
      (stopAt xs r ys h).1, (stopAt xs r ys h).2, chunksAppend _ r ys h]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

private theorem chunksBoth {x y : ByteArray} {xs ys : List Record}
    (a : E2store.decodeFile x = .ok xs) (b : E2store.decodeFile y = .ok ys) :
    E2store.decodeFile (x ++ y) = .ok (xs ++ ys) ∧
    chunks (xs ++ ys) = chunks xs ++ (chunks ys).map (chunk x.size) := by
  obtain ⟨ax,hx,vx⟩ := E2store.decodeFile_eq_ok_iff.mp a
  obtain ⟨ay,hy,vy⟩ := E2store.decodeFile_eq_ok_iff.mp b
  constructor
  · apply E2store.decodeFile_eq_ok_iff.mpr
    refine ⟨(E2store.decode_append_iff ax).mpr ay, ?_, ?_⟩
    · cases xs with
      | nil => cases hx
      | cons => exact hx
    · intro r hr
      exact (List.mem_append.mp hr).elim (vx r) (vy r)
  · rw [E2store.size_of_encode_eq_ok (E2store.encode_decode ax)]
    unfold chunks
    rw [placeBoth, ← chunkPlus]
    cases ys with
    | nil => cases hy
    | cons r ys =>
      rw [placeCons, List.map_cons]
      exact chunksAppend _ _ _ (Option.some.inj hy)
private def scan (p : Preset) (c : Config) (x : Nat × List Located) :=
  readGroup p c x.1 x.2

private theorem run {x : ByteArray} {xs : List Record}
    (a : E2store.decodeFile x = .ok xs) (p : Preset) (c : Config) :
    decodeEra p c x = (chunks xs).mapM (scan p c) := by
  unfold decodeEra
  rw [a]
  rfl

private theorem fileOf {p : Preset} {c : Config} {x : ByteArray} {gs : List (EraGroup p)}
    (h : decodeEra p c x = .ok gs) : ∃ xs, E2store.decodeFile x = .ok xs := by
  unfold decodeEra at h
  cases hx : E2store.decodeFile x with
  | error e => rw [hx] at h; cases h
  | ok xs => exact ⟨_, rfl⟩

private theorem starts {p : Preset} {c : Config} {x : ByteArray} {gs : List (EraGroup p)}
    {xs : List Record} (h : decodeEra p c x = .ok gs) (a : E2store.decodeFile x = .ok xs) :
    gs.map EraGroup.versionAt = (chunks xs).map Prod.fst := by
  rw [run a] at h
  refine map_of_mapM_ok (fun t g hg => ?_) h
  exact (read p c 0 t.1 t.2).2 g hg

private theorem pair {α β γ : Type} (f : α → β → γ) (a : Except EraError α)
    (b : Except EraError β) :
    (do let x ← a; let y ← b; pure (f x y) : Except EraError γ).mapError EraError.code =
    (do let x ← a.mapError EraError.code; let y ← b.mapError EraError.code; pure (f x y)) := by
  cases a <;> cases b <;> rfl

private theorem allMoved (p : Preset) (c : Config) (k : Nat) (gs : List (Nat × List Located)) :
    ((gs.map (chunk k)).mapM (scan p c)).mapError EraError.code =
      ((gs.mapM (scan p c)).map (List.map (rebase k))).mapError EraError.code := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have head : (scan p c (chunk k g)).mapError EraError.code =
        ((scan p c g).map (rebase k)).mapError EraError.code :=
      (read p c k g.1 g.2).1
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, pair List.cons, head, ih]
    cases scan p c g <;> cases gs.mapM (scan p c) <;> rfl

-- First failure by file order, or the exact concatenated group sequence.
private theorem join (p : Preset) (c : Config) {x y : ByteArray} {xs ys : List Record}
    (a : E2store.decodeFile x = .ok xs) (b : E2store.decodeFile y = .ok ys) :
    (decodeEra p c (x ++ y)).mapError EraError.code =
      (do let left ← (decodeEra p c x).mapError EraError.code
          let right ← (decodeEra p c y).mapError EraError.code
          pure (left ++ right.map (rebase x.size))) := by
  obtain ⟨file,layout⟩ := chunksBoth a b
  rw [run file, layout, List.mapM_append, pair (fun a b => a ++ b), allMoved, run a, run b]
  cases (chunks xs).mapM (scan p c) <;> cases (chunks ys).mapM (scan p c) <;> rfl

private theorem together {p : Preset} {c : Config} {x y : ByteArray} {xs ys : List Record}
    (a : E2store.decodeFile x = .ok xs) (b : E2store.decodeFile y = .ok ys)
    (gs : List (EraGroup p)) :
    decodeEra p c (x ++ y) = .ok gs ↔
      ∃ left right, decodeEra p c x = .ok left ∧ decodeEra p c y = .ok right ∧
        gs = left ++ right.map (rebase x.size) := by
  have h := join p c a b
  cases ha : decodeEra p c x <;> cases hb : decodeEra p c y <;>
    cases hc : decodeEra p c (x ++ y) <;>
    simp only [ha,hb,hc,Except.mapError,bind,Except.bind,pure,Except.pure,
      Except.ok.injEq, Except.error.injEq, reduceCtorEq] at h ⊢ <;>
    simp_all [eq_comm]
-- Recover a Version record at the exact cut, without a second parser.
private theorem skipFirst (xs : List Located) :
    ∀ r ∈ (xs.dropWhile (·.2.type != VERSION)).head?, r.2.type = VERSION := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x.2.type = VERSION
    · simp [h]
    · simpa [h] using ih

private theorem mark (xs : List Located)
    (first : ∀ r ∈ xs.head?, r.2.type = VERSION) (n : Nat)
    (h : n ∈ (groupsOf xs).map Prod.fst) :
    ∃ r : Record, (n,r) ∈ xs ∧ r.type = VERSION := by
  have bounded : ∀ (m : Nat) (ys : List Located), ys.length ≤ m →
      (∀ r ∈ ys.head?, r.2.type = VERSION) → n ∈ (groupsOf ys).map Prod.fst →
      ∃ r : Record, (n,r) ∈ ys ∧ r.type = VERSION := by
    intro m
    induction m with
    | zero =>
      intro ys le
      have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
      simp [nil]
    | succ m ih =>
      intro l le hv hm
      cases l with
      | nil => simp at hm
      | cons y ys =>
      rw [groupsOf_cons, List.map_cons, List.mem_cons] at hm
      cases hm with
      | inl eq =>
        rw [eq]
        exact ⟨y.2, List.mem_cons_self, hv y rfl⟩
      | inr later =>
        have short : ys.length ≤ m := Nat.le_of_succ_le_succ le
        obtain ⟨r, hr, version⟩ := ih _ (Nat.le_trans (List.dropWhile_suffix _).length_le short)
          (skipFirst ys) later
        exact ⟨r, List.mem_cons_of_mem y ((List.dropWhile_suffix _).subset hr), version⟩
  exact bounded _ xs (Nat.le_refl _) first h

private theorem prefixSize {r : Record} {n : Nat} (rs : List Record)
    (pos : Nat) (h : (n,r) ∈ place pos rs) :
    ∃ l t, rs = l ++ r :: t ∧ pos + E2store.encodedSize l = n := by
  induction rs generalizing pos with
  | nil => simp [place] at h
  | cons a rs ih =>
    rw [placeCons,List.mem_cons] at h
    cases h with
    | inl eq =>
      cases eq
      exact ⟨[], rs, rfl, Nat.add_zero _⟩
    | inr h =>
      obtain ⟨l, t, eq, size⟩ := ih _ h
      refine ⟨a::l,t,by rw [eq,List.cons_append],?_⟩
      rw [E2store.encodedSize_cons]
      omega

private theorem splitBytes {l r : List Record} {x y : ByteArray}
    (h : E2store.decode (x ++ y) = .ok (l ++ r))
    (size : E2store.encodedSize l = x.size) :
    E2store.decode x = .ok l ∧ E2store.decode y = .ok r := by
  have en := E2store.encode_decode h
  rw [E2store.encode_append] at en
  cases hl : E2store.encode l with
  | error => rw [hl] at en; cases en
  | ok a =>
    rw [hl] at en
    cases hr : E2store.encode r with
    | error => rw [hr] at en; cases en
    | ok b =>
      rw [hr] at en
      have eq : a ++ b = x ++ y := Except.ok.inj en
      have left := ByteArray.append_inj_left eq ((E2store.size_of_encode_eq_ok hl).trans size)
      subst a
      rw [ByteArray.append_right_inj] at eq
      subst b
      exact ⟨E2store.decode_encode hl,E2store.decode_encode hr⟩

private theorem cutFiles {p : Preset} {c : Config} {x y : ByteArray} {gs : List (EraGroup p)}
    (h : decodeEra p c (x ++ y) = .ok gs)
    (pos : 0 < x.size) (atStart : x.size ∈ gs.map EraGroup.versionAt) :
    ∃ l r, E2store.decodeFile x = .ok l ∧ E2store.decodeFile y = .ok r := by
  obtain ⟨rs,file⟩ := fileOf h
  rw [starts h file] at atStart
  obtain ⟨whole,first,valid⟩ := E2store.decodeFile_eq_ok_iff.mp file
  have firstAt : ∀ r ∈ (place 0 rs).head?, r.2.type = VERSION := by
    cases rs with
    | nil => cases first
    | cons a rs =>
      rw [placeCons]
      simp [show a.type = VERSION from Option.some.inj first]
  obtain ⟨r,hr,hv⟩ := mark _ firstAt _ atStart
  obtain ⟨l,t,eq,size⟩ := prefixSize _ _ hr
  rw [Nat.zero_add] at size
  subst rs
  obtain ⟨left,right⟩ := splitBytes whole size
  refine ⟨l,r::t,E2store.decodeFile_eq_ok_iff.mpr ⟨left,?_,?_⟩,
    E2store.decodeFile_eq_ok_iff.mpr ⟨right,congrArg some hv,?_⟩⟩
  · cases l with
    | nil => simp [← size] at pos
    | cons => exact first
  · exact fun s hs => valid s (List.mem_append_left _ hs)
  · exact fun s hs => valid s (List.mem_append_right _ hs)

private theorem firstStart {p : Preset} {c : Config} {x : ByteArray} {gs : List (EraGroup p)}
    (h : decodeEra p c x = .ok gs) :
    0 < x.size ∧ 0 ∈ gs.map EraGroup.versionAt := by
  obtain ⟨rs,file⟩ := fileOf h
  rw [starts h file]
  obtain ⟨whole,first,_⟩ := E2store.decodeFile_eq_ok_iff.mp file
  cases rs with
  | nil => cases first
  | cons r rs =>
    rw [E2store.size_of_encode_eq_ok (E2store.encode_decode whole), E2store.encodedSize_cons]
    refine ⟨by omega,?_⟩
    rw [chunks,placeCons,groupsOf_cons,List.map_cons]
    exact List.mem_cons_self
private theorem glue {p : Preset} {c : Config} {x y : ByteArray}
    {ls rs : List (EraGroup p)} (a : decodeEra p c x = .ok ls) (b : decodeEra p c y = .ok rs) :
    decodeEra p c (x ++ y) = .ok (ls ++ rs.map (rebase x.size)) := by
  obtain ⟨_,left⟩ := fileOf a
  obtain ⟨_,right⟩ := fileOf b
  exact (together left right _).mpr ⟨_,_,a,b,rfl⟩

private theorem recover {p : Preset} {c : Config} {x y : ByteArray} {gs : List (EraGroup p)}
    (h : decodeEra p c (x ++ y) = .ok gs) :
    (∃ ls rs, decodeEra p c x = .ok ls ∧ decodeEra p c y = .ok rs) ↔
      0 < x.size ∧ x.size ∈ gs.map EraGroup.versionAt := by
  constructor
  · rintro ⟨ls,rs,a,b⟩
    have eq := Except.ok.inj (h.symm.trans (glue a b))
    obtain ⟨g,hg,zero⟩ := List.mem_map.mp (firstStart b).2
    rw [eq,List.map_append]
    refine ⟨(firstStart a).1,List.mem_append_right _
      (List.mem_map.mpr ⟨rebase x.size g,List.mem_map.mpr ⟨g,hg,rfl⟩,?_⟩)⟩
    exact (congrArg (x.size + ·) zero).trans (Nat.add_zero _)
  · rintro ⟨pos,start⟩
    obtain ⟨_,_,a,b⟩ := cutFiles h pos start
    obtain ⟨ls,rs,left,right,_⟩ := (together a b _).mp h
    exact ⟨ls,rs,left,right⟩

private def undo {p : Preset} (k : Nat) (g : EraGroup p) : EraGroup p :=
  { g with
    versionAt := g.versionAt - k
    blockIndex := g.blockIndex.map (fun i => (i.1 - k, i.2))
    stateIndex := (g.stateIndex.1 - k,g.stateIndex.2) }

private theorem undoMove {p : Preset} (k : Nat) (g : EraGroup p) :
    undo k (rebase k g) = g := by
  cases g with
  | mk v era blocks f s o bi si =>
    cases bi <;> simp [undo, rebase, addIndex]

private theorem extractBoth {p : Preset} {c : Config} {x y : ByteArray}
    {ls rs : List (EraGroup p)} (a : decodeEra p c x = .ok ls) (_b : decodeEra p c y = .ok rs) :
    let gs := ls ++ rs.map (rebase x.size)
    let test := fun g : EraGroup p => decide (g.versionAt < x.size)
    gs.takeWhile test = ls ∧ (gs.dropWhile test).map (undo x.size) = rs := by
  intro gs test
  have left : ∀ g ∈ ls, test g = true := by
    intro g hg
    have hs := (E2store.readHeader_eq_ok (decodeEra_versionAt a hg)).1
    exact decide_eq_true (show g.versionAt < x.size by omega)
  have right : (rs.map (rebase x.size)).takeWhile test = [] ∧
      (rs.map (rebase x.size)).dropWhile test = rs.map (rebase x.size) := by
    cases rs with
    | nil => exact ⟨rfl,rfl⟩
    | cons g rs =>
      have he : test (rebase x.size g) = false :=
        decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right x.size g.versionAt))
      simp [he]
  unfold gs
  rw [List.takeWhile_append_of_pos left,List.dropWhile_append_of_pos left,
    right.1,right.2,List.append_nil,List.map_map]
  simp [Function.comp_def, undoMove]
private def bytes (xs : List ByteArray) := xs.foldr (· ++ ·) ByteArray.empty

private theorem bytesAppend (xs ys : List ByteArray) :
    bytes (xs ++ ys) = bytes xs ++ bytes ys := by
  induction xs with
  | nil => exact ByteArray.empty_append.symm
  | cons x xs ih =>
    change x ++ bytes (xs ++ ys) = (x ++ bytes xs) ++ bytes ys
    rw [ih,ByteArray.append_assoc]

private def stitch {p : Preset} (xs : List ByteArray) (outputs : List (List (EraGroup p))) :=
  (xs.zip outputs).foldr (fun t acc => t.2 ++ acc.map (rebase t.1.size)) []

private theorem paste {p : Preset} {c : Config} {xs : List ByteArray}
    (ne : xs ≠ []) {out : List (List (EraGroup p))}
    (h : xs.mapM (decodeEra p c) = .ok out) :
    decodeEra p c (bytes xs) = .ok (stitch xs out) := by
  induction xs generalizing out with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    obtain ⟨gs,rest,a,b,rfl⟩ := mapM_cons_ok.mp h
    by_cases last : xs = []
    · subst xs
      simp [bytes,stitch,a]
    · exact glue a (ih last b)

private theorem rightMark {p : Preset} {c : Config} {x : ByteArray}
    {ls : List (EraGroup p)} (a : decodeEra p c x = .ok ls)
    (rs : List (EraGroup p)) (n : Nat)
    (h : x.size + n ∈ (ls ++ rs.map (rebase x.size)).map EraGroup.versionAt) :
    n ∈ rs.map EraGroup.versionAt := by
  rw [List.map_append,List.mem_append] at h
  cases h with
  | inl left =>
    obtain ⟨g, hg, atPos⟩ := List.mem_map.mp left
    have hs := (E2store.readHeader_eq_ok (decodeEra_versionAt a hg)).1
    omega
  | inr right =>
    obtain ⟨_, hg, atPos⟩ := List.mem_map.mp right
    obtain ⟨g, mem, rfl⟩ := List.mem_map.mp hg
    exact List.mem_map.mpr ⟨g, mem, Nat.add_left_cancel atPos⟩

-- A partition aligns when every piece is nonempty and starts at a decoded Version position.
private def aligned {p : Preset} (xs : List ByteArray) (gs : List (EraGroup p)) :=
  ∀ (pre : List ByteArray) (x : ByteArray) (post : List ByteArray), xs = pre ++ x :: post →
    0 < x.size ∧ (bytes pre).size ∈ gs.map EraGroup.versionAt

private theorem required {p : Preset} {c : Config} {xs : List ByteArray} {gs : List (EraGroup p)}
    (whole : decodeEra p c (bytes xs) = .ok gs)
    {out} (h : xs.mapM (decodeEra p c) = .ok out) : aligned xs gs := by
  intro pre x post eq
  subst xs
  have each := mapM_ok_of_mem h
  obtain ⟨_,hx⟩ := each x (List.mem_append_right _ List.mem_cons_self)
  refine ⟨(firstStart hx).1,?_⟩
  by_cases initial : pre = []
  · subst pre
    exact (firstStart whole).2
  obtain ⟨_,l⟩ := mapM_exists_ok
    (fun t ht => each t (List.mem_append_left (x::post) ht) : ∀ t ∈ pre, _)
  obtain ⟨_,r⟩ := mapM_exists_ok
    (fun t ht => each t (List.mem_append_right pre ht) : ∀ t ∈ x::post, _)
  rw [bytesAppend] at whole
  exact ((recover whole).mp ⟨_,_,paste initial l,paste (List.cons_ne_nil _ _) r⟩).2

private theorem separate {p : Preset} {c : Config} {xs : List ByteArray} {gs : List (EraGroup p)}
    (whole : decodeEra p c (bytes xs) = .ok gs) (ok : aligned xs gs) :
    ∃ out, xs.mapM (decodeEra p c) = .ok out := by
  induction xs generalizing gs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [bytes,List.foldr_cons,List.foldr_nil,ByteArray.append_empty] at whole
      exact ⟨[gs],mapM_cons_ok.mpr ⟨gs,[],whole,rfl,rfl⟩⟩
    | cons y ys =>
      have pos := (ok [] x (y::ys) rfl).1
      have mark := (ok [x] y ys rfl).2
      simp only [bytes,List.foldr_cons,List.foldr_nil,ByteArray.append_empty] at mark
      change decodeEra p c (x ++ bytes (y::ys)) = .ok gs at whole
      obtain ⟨ls,rs,a,b⟩ := (recover whole).mpr ⟨pos,mark⟩
      have eq := Except.ok.inj (whole.symm.trans (glue a b))
      have tail : aligned (y::ys) rs := by
        intro pre z post e
        obtain ⟨nonempty,start⟩ :=
          ok (x::pre) z post (congrArg (List.cons x) e)
        change (x ++ bytes pre).size ∈ gs.map EraGroup.versionAt at start
        rw [ByteArray.size_append,eq] at start
        exact ⟨nonempty,rightMark a rs _ start⟩
      obtain ⟨out,hout⟩ := ih b tail
      exact ⟨ls::out,mapM_cons_ok.mpr ⟨ls,out,a,hout,rfl⟩⟩
/-- Decoding the concatenation of two e2store files matches decoding each and shifting positions. -/
theorem decodeEra_append_mapError (preset : Preset) (config : Config)
    -- The left and right e2store byte arrays.
    {x y : ByteArray} {leftRecords rightRecords : List Record}
    -- The left input decodes as an e2store file.
    (leftE2 : E2store.decodeFile x = .ok leftRecords)
    -- The right input decodes as an e2store file.
    (rightE2 : E2store.decodeFile y = .ok rightRecords) :
    -- Up to error code, decoding the concatenation equals decoding both halves and shifting.
    (decodeEra preset config (x ++ y)).mapError EraError.code =
      (do
        let left ← (decodeEra preset config x).mapError EraError.code
        let right ← (decodeEra preset config y).mapError EraError.code
        pure (left ++ right.map (EraGroup.shiftUp x.size))) :=
  join preset config leftE2 rightE2

/-- An accepted era file splits into two accepted files exactly at a positive group start. -/
theorem decodeEra_append_splits_iff {preset : Preset} {config : Config}
    -- The two byte halves and the decoded groups of their concatenation.
    {x y : ByteArray} {groups : List (EraGroup preset)}
    -- The concatenation decodes as an era file.
    (whole : decodeEra preset config (x ++ y) = .ok groups) :
    -- Both halves decode independently iff the split is positive and at a group Version position.
    (∃ left right, decodeEra preset config x = .ok left ∧ decodeEra preset config y = .ok right) ↔
      0 < x.size ∧ x.size ∈ groups.map EraGroup.versionAt :=
  recover whole

/-- At a valid group boundary, the left half decodes to the groups starting before the split. -/
theorem decodeEra_left_of_append {preset : Preset} {config : Config}
    -- The two byte halves and the decoded groups of their concatenation.
    {x y : ByteArray} {groups : List (EraGroup preset)}
    -- The concatenation decodes as an era file.
    (whole : decodeEra preset config (x ++ y) = .ok groups)
    -- The left half is nonempty.
    (pos : 0 < x.size)
    -- The split lies at a group Version position.
    (boundary : x.size ∈ groups.map EraGroup.versionAt) :
    -- The left half decodes to the prefix of groups before the split.
    decodeEra preset config x =
      .ok (groups.takeWhile (fun g => decide (g.versionAt < x.size))) := by
  obtain ⟨ls, rs, leftOk, rightOk⟩ := (recover whole).mpr ⟨pos, boundary⟩
  have eq := Except.ok.inj (whole.symm.trans (glue leftOk rightOk))
  obtain ⟨leftEq, _⟩ := extractBoth leftOk rightOk
  rw [eq]
  exact leftOk.trans (congrArg Except.ok leftEq.symm)

/-- At a valid group boundary, the right half decodes to the remaining groups shifted down. -/
theorem decodeEra_right_of_append {preset : Preset} {config : Config}
    -- The two byte halves and the decoded groups of their concatenation.
    {x y : ByteArray} {groups : List (EraGroup preset)}
    -- The concatenation decodes as an era file.
    (whole : decodeEra preset config (x ++ y) = .ok groups)
    -- The left half is nonempty.
    (pos : 0 < x.size)
    -- The split lies at a group Version position.
    (boundary : x.size ∈ groups.map EraGroup.versionAt) :
    -- The right half decodes to the remaining groups with positions shifted down.
    decodeEra preset config y =
      .ok ((groups.dropWhile (fun g => decide (g.versionAt < x.size))).map
        (EraGroup.shiftDown x.size)) := by
  obtain ⟨ls, rs, leftOk, rightOk⟩ := (recover whole).mpr ⟨pos, boundary⟩
  have eq := Except.ok.inj (whole.symm.trans (glue leftOk rightOk))
  obtain ⟨_, rightEq⟩ := extractBoth leftOk rightOk
  rw [eq]
  exact rightOk.trans (congrArg Except.ok rightEq.symm)

/-- Concatenating a nonempty list of accepted era files decodes to their shifted groups. -/
theorem decodeEra_concat_of_mapM {preset : Preset} {config : Config}
    -- The list of era files and their decoded group lists.
    {xs : List ByteArray} {out : List (List (EraGroup preset))}
    -- The list of files is nonempty.
    (nonempty : xs ≠ [])
    -- Each file decodes as an era file.
    (each : xs.mapM (decodeEra preset config) = .ok out) :
    -- Their byte concatenation decodes to the right-folded shifted concatenation of groups.
    decodeEra preset config (xs.foldr (· ++ ·) ByteArray.empty) =
      .ok ((xs.zip out).foldr
        (fun t acc => t.2 ++ acc.map (EraGroup.shiftUp t.1.size)) []) :=
  paste nonempty each

/-- Every piece of a partition decodes independently iff each is nonempty at a group start. -/
theorem decodeEra_partition_iff {preset : Preset} {config : Config}
    -- The byte pieces and the decoded groups of their concatenation.
    {xs : List ByteArray} {groups : List (EraGroup preset)}
    -- The concatenated pieces decode as an era file.
    (whole : decodeEra preset config (xs.foldr (· ++ ·) ByteArray.empty) = .ok groups) :
    -- Every piece decodes independently iff each piece is nonempty and starts at a group Version.
    (∃ out, xs.mapM (decodeEra preset config) = .ok out) ↔
      ∀ (pre : List ByteArray) (x : ByteArray) (post : List ByteArray),
        xs = pre ++ x :: post →
        0 < x.size ∧ (pre.foldr (· ++ ·) ByteArray.empty).size ∈ groups.map EraGroup.versionAt :=
  ⟨fun ⟨_, out⟩ => required whole out, separate whole⟩

end EthLib.Consensus.History
