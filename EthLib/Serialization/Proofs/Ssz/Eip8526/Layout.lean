module

public import EthLib.Serialization.Proofs.Ssz.Codec.Admits
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingShape
public import EthLib.Serialization.Proofs.Ssz.Codec.Layout
public import EthLib.Serialization.Proofs.Ssz.Codec.RoundTrip
public import EthLib.Serialization.Proofs.Ssz.Eip8526.Tree

/-!
# Proofs: EIP-8526 layout invariants

Width, mix-in presence, shape alignment, child admissibility, and injectivity of `merkleLayout8526`.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

/-- Extract a member's well-formedness from `Desc.allWellFormed`. -/
private theorem allWellFormed_mem :
    ∀ {ds : List Desc}, Desc.allWellFormed ds = .ok () →
      ∀ d ∈ ds, d.wellFormed = .ok ()
  | [], _, _, h => by cases h
  | d :: ds, h, x, hx => by
    simp only [Desc.allWellFormed, bind, Except.bind] at h
    cases hd : d.wellFormed with
    | error _ => rw [hd] at h; cases h
    | ok _ =>
      rw [hd] at h; dsimp only at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hd
      · exact allWellFormed_mem h x hx'

/-- Every option returned by `lookupOption` is a member of `options`. -/
private theorem lookupOption_mem {selectors : List Nat} {options : List Desc} {sel : Nat}
    {chosen : Desc} (h : lookupOption selectors options sel = .ok chosen) :
    chosen ∈ options := by
  unfold lookupOption at h
  split at h
  · split at h
    · cases h; exact List.mem_of_getElem? ‹_›
    · cases h
  · split at h <;> cases h

/-- Helper: `zip` injectivity on the second list when first lists match and lengths equal. -/
private theorem zip_snd_inj {α β : Type} {xs : List α} {ys zs : List β}
    (hy : xs.length = ys.length) (hz : xs.length = zs.length)
    (heq : xs.zip ys = xs.zip zs) : ys = zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys <;> cases zs <;> simp at hy hz ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases zs with
      | nil => simp at hz
      | cons z zs =>
        simp only [List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq] at heq
        exact congrArg₂ List.cons heq.1.2 (ih (by simpa using hy) (by simpa using hz) heq.2)


/-- Helper: injectivity of `List.map` for an injective function. -/
private theorem list_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {xs ys : List α} (h : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons (hf x y h.1) (ih h.2)

/-- Helper: extracting `sequenceLayout40` chunk width. -/
private theorem sequenceLayout40_widths {elem : Desc} {xs : List Value}
    {positions : Option Nat} {mixin : Option Bytes} {layout : MerkleLayout}
    (h : sequenceLayout40 elem xs positions mixin = .ok layout) :
    (∀ chunks, layout.leaves = .packed chunks →
      ∀ c ∈ chunks.toList, c.size = bytesPerChunk40) ∧
    layout.mixin = mixin := by
  unfold sequenceLayout40 at h
  split at h
  · simp only [bind, Except.bind] at h
    cases hp : packBasic40 elem xs with
    | error _ => rw [hp] at h; cases h
    | ok chunks =>
      rw [hp] at h; dsimp only at h
      cases positions with
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨fun ch hch => by cases hch; exact packBasic40_width hp, rfl⟩
      | some count =>
        cases hc : chunksForBasic40 elem count with
        | error _ => simp [hc, Functor.map, Except.map] at h
        | ok cap =>
          simp only [hc, Functor.map, Except.map, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨fun ch hch => by cases hch; exact packBasic40_width hp, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ hch => (by cases hch), rfl⟩

/-- Every packed chunk and mix-in word in `merkleLayout8526` is 40 bytes wide. -/
theorem merkleLayout8526_widths {shape : Desc} {value : Value} {layout : MerkleLayout}
    (laid : merkleLayout8526 shape value = .ok layout) :
    (∀ chunks, layout.leaves = .packed chunks →
      ∀ c ∈ chunks.toList, c.size = bytesPerChunk40) ∧
    (∀ word, layout.mixin = some word → word.size = bytesPerChunk40) := by
  cases shape with
  | bool | uint _ =>
    unfold merkleLayout8526 fixedLeaf40 at laid
    simp only [bind, Except.bind] at laid
    cases hs : serialize _ value with
    | error _ => rw [hs] at laid; cases laid
    | ok enc =>
      rw [hs] at laid; dsimp only at laid
      cases hp : padToChunk40 enc with
      | error _ => rw [hp] at laid; cases laid
      | ok chunk =>
        rw [hp] at laid; dsimp only at laid
        simp only [pure, Except.pure, Except.ok.injEq] at laid
        subst laid
        refine ⟨fun ch hch c hc => ?_, fun _ hm => by cases hm⟩
        cases hch
        simp only [List.mem_singleton] at hc
        subst hc
        exact padToChunk40_size hp
  | byteVector n =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases laid
      exact ⟨fun ch hch => by cases hch; exact packBytes40_mem_size _, fun _ hm => by cases hm⟩
  | byteList lim =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w =>
        rw [hw] at laid; dsimp only at laid
        cases laid
        exact ⟨fun ch hch => by cases hch; exact packBytes40_mem_size _,
          fun word hm => by cases hm; exact lengthWord40_size hw⟩
  | bitVector n =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases laid
      exact ⟨fun ch hch => by cases hch; exact packBits40_width _, fun _ hm => by cases hm⟩
  | bitList lim =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w =>
        rw [hw] at laid; dsimp only at laid
        cases laid
        exact ⟨fun ch hch => by cases hch; exact packBits40_width _,
          fun word hm => by cases hm; exact lengthWord40_size hw⟩
  | progressiveBitList lim =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases hb : boundCheck lim _ with
    | error _ => rw [hb] at laid; cases laid
    | ok _ =>
      rw [hb] at laid; dsimp only at laid
      cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w =>
        rw [hw] at laid; dsimp only at laid
        cases laid
        exact ⟨fun ch hch => by cases hch; exact packBits40_width _,
          fun word hm => by cases hm; exact lengthWord40_size hw⟩
  | vector elem n =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · obtain ⟨hp, hm⟩ := sequenceLayout40_widths laid
      exact ⟨hp, fun _ h => by rw [hm] at h; cases h⟩
  | list elem lim =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w =>
        rw [hw] at laid; dsimp only at laid
        obtain ⟨hp, hm⟩ := sequenceLayout40_widths laid
        exact ⟨hp, fun word h => by rw [hm] at h; cases h; exact lengthWord40_size hw⟩
  | progressiveList elem lim =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases hb : boundCheck lim _ with
    | error _ => rw [hb] at laid; cases laid
    | ok _ =>
      rw [hb] at laid; dsimp only at laid
      cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w =>
        rw [hw] at laid; dsimp only at laid
        obtain ⟨hp, hm⟩ := sequenceLayout40_widths laid
        exact ⟨hp, fun word h => by rw [hm] at h; cases h; exact lengthWord40_size hw⟩
  | container _ fields =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases laid
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | progressiveContainer active _ fields =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases hs : layoutSlots active fields _ with
    | error _ => rw [hs] at laid; cases laid
    | ok slots =>
      rw [hs] at laid; dsimp only at laid
      cases hw : activeFieldsWord40 active with
      | error _ => rw [hw] at laid; cases laid
      | ok w =>
        rw [hw] at laid; dsimp only at laid
        cases laid
        exact ⟨fun _ h => (by cases h),
          fun word hm => by cases hm; exact activeFieldsWord40_size hw⟩
  | compatibleUnion sels opts =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases hl : lookupOption sels opts _ with
    | error _ => rw [hl] at laid; cases laid
    | ok chosen =>
      rw [hl] at laid; dsimp only at laid
      cases hw : selectorWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w =>
        rw [hw] at laid; dsimp only at laid
        cases laid
        exact ⟨fun _ h => (by cases h), fun word hm => by cases hm; exact selectorWord40_size hw⟩

/-- Whether `shape` mixes in a length, active-fields, or selector word. -/
private def shapeHasMixin : Desc → Bool
  | .byteList _ | .bitList _ | .progressiveBitList _
  | .list _ _ | .progressiveList _ _
  | .progressiveContainer _ _ _ | .compatibleUnion _ _ => true
  | _ => false

/-- Whether `merkleLayout8526` mixes in a word depends only on `shape`. -/
private theorem merkleLayout8526_mixed {shape : Desc} {value : Value} {layout : MerkleLayout}
    (laid : merkleLayout8526 shape value = .ok layout) :
    layout.mixin.isSome = shapeHasMixin shape := by
  cases shape with
  | bool | uint _ =>
    unfold merkleLayout8526 fixedLeaf40 at laid
    simp only [bind, Except.bind] at laid
    cases hs : serialize _ value with
    | error _ => rw [hs] at laid; cases laid
    | ok enc =>
      rw [hs] at laid; dsimp only at laid
      cases hp : padToChunk40 enc with
      | error _ => rw [hp] at laid; cases laid
      | ok chunk => rw [hp] at laid; dsimp only at laid; cases laid; rfl
  | byteVector _ | bitVector _ | container _ _ =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases laid; rfl
  | byteList _ | bitList _ =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w => rw [hw] at laid; dsimp only at laid; cases laid; rfl
  | progressiveBitList lim =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases hb : boundCheck lim _ with
    | error _ => rw [hb] at laid; cases laid
    | ok _ =>
      rw [hb] at laid; dsimp only at laid
      cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w => rw [hw] at laid; dsimp only at laid; cases laid; rfl
  | vector _ _ =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · rw [(sequenceLayout40_widths laid).2]; rfl
  | list _ _ =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    split at laid
    · cases laid
    · cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w => rw [hw] at laid; dsimp only at laid; rw [(sequenceLayout40_widths laid).2]; rfl
  | progressiveList lim _ =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases hb : boundCheck _ _ with
    | error _ => rw [hb] at laid; cases laid
    | ok _ =>
      rw [hb] at laid; dsimp only at laid
      cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok w => rw [hw] at laid; dsimp only at laid; rw [(sequenceLayout40_widths laid).2]; rfl
  | progressiveContainer active _ fields =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases hs : layoutSlots active fields _ with
    | error _ => rw [hs] at laid; cases laid
    | ok _ =>
      rw [hs] at laid; dsimp only at laid
      cases hw : activeFieldsWord40 active with
      | error _ => rw [hw] at laid; cases laid
      | ok _ => rw [hw] at laid; dsimp only at laid; cases laid; rfl
  | compatibleUnion sels opts =>
    cases value <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases hl : lookupOption sels opts _ with
    | error _ => rw [hl] at laid; cases laid
    | ok _ =>
      rw [hl] at laid; dsimp only at laid
      cases hw : selectorWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok _ => rw [hw] at laid; dsimp only at laid; cases laid; rfl

/-- Mixing presence in `merkleLayout8526` depends only on the type `shape`. -/
theorem merkleLayout8526_mixin_presence {shape : Desc} {left right : Value}
    {first second : MerkleLayout}
    (laid : merkleLayout8526 shape left = .ok first)
    (otherLaid : merkleLayout8526 shape right = .ok second) :
    first.mixin.isSome = second.mixin.isSome :=
  (merkleLayout8526_mixed laid).trans (merkleLayout8526_mixed otherLaid).symm

/-- Equal `sequenceLayout40` outputs determine equal element lists when lengths match. -/
private theorem sequenceLayout40_injective {elem : Desc} {xs ys : List Value}
    {pos : Option Nat} {m : Option Bytes} {layout : MerkleLayout}
    (sound : elem.wellFormed = .ok ())
    (hxs : ∀ v ∈ xs, Fits elem v) (hys : ∀ v ∈ ys, Fits elem v)
    (hlen : xs.length = ys.length)
    (h1 : sequenceLayout40 elem xs pos m = .ok layout)
    (h2 : sequenceLayout40 elem ys pos m = .ok layout) : xs = ys := by
  unfold sequenceLayout40 at h1 h2
  split at h1
  · rename_i hbasic
    simp only [hbasic, ite_true, bind, Except.bind] at h2
    simp only [bind, Except.bind] at h1
    cases hp1 : packBasic40 elem xs with
    | error _ => rw [hp1] at h1; cases h1
    | ok ch1 =>
      cases hp2 : packBasic40 elem ys with
      | error _ => rw [hp2] at h2; cases h2
      | ok ch2 =>
        rw [hp1] at h1; dsimp only at h1
        rw [hp2] at h2; dsimp only at h2
        have hcheq : ch1 = ch2 := by
          cases pos with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
            have heq := h1.trans h2.symm
            cases heq; rfl
          | some c =>
            cases hc : chunksForBasic40 elem c with
            | error _ => simp [hc, Functor.map, Except.map] at h1
            | ok cap =>
              simp only [hc, Functor.map, Except.map, pure, Except.pure, Except.ok.injEq] at h1 h2
              have heq := h1.trans h2.symm
              cases heq; rfl
        subst hcheq
        exact packBasic40_injective sound hbasic hlen hxs hys hp1 hp2
  · rename_i hnb
    simp only [pure, Except.pure, Except.ok.injEq] at h1
    simp only [hnb, Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq] at h2
    have heq := h1.trans h2.symm
    simp only [MerkleLayout.nesting, MerkleLayout.mk.injEq, Leaves.nested.injEq] at heq
    exact list_map_inj (fun _ _ h => by cases h; rfl) heq.1

/-- Equal `merkleLayout8526` outputs determine equal admissible values. -/
theorem merkleLayout8526_injective {shape : Desc} {left right : Value} {layout : MerkleLayout}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (first : merkleLayout8526 shape left = .ok layout)
    (second : merkleLayout8526 shape right = .ok layout) : left = right := by
  cases shape with
  | bool | uint _ =>
    unfold merkleLayout8526 fixedLeaf40 at first second
    simp only [bind, Except.bind] at first second
    cases hs1 : serialize _ left with
    | error _ => rw [hs1] at first; cases first
    | ok b1 =>
      cases hs2 : serialize _ right with
      | error _ => rw [hs2] at second; cases second
      | ok b2 =>
        rw [hs1] at first; dsimp only at first
        rw [hs2] at second; dsimp only at second
        cases hp1 : padToChunk40 b1 with
        | error _ => rw [hp1] at first; cases first
        | ok c1 =>
          cases hp2 : padToChunk40 b2 with
          | error _ => rw [hp2] at second; cases second
          | ok c2 =>
            rw [hp1] at first; dsimp only at first
            rw [hp2] at second; dsimp only at second
            simp only [pure, Except.pure, Except.ok.injEq] at first second
            have hcEq : c1 = c2 := by
              have h := first.trans second.symm
              cases h; rfl
            subst hcEq
            unfold padToChunk40 at hp1 hp2
            split at hp1
            · split at hp2
              · simp only [Except.ok.injEq] at hp1 hp2
                have hszEq : b1.size = b2.size := by
                  cases leftFits; cases rightFits
                  unfold serialize at hs1 hs2
                  first
                  | (cases hs1; cases hs2; rfl)
                  | (split at hs1
                     · split at hs2
                       · cases hs1; cases hs2; simp [uintBytes_size]
                       · cases hs2
                     · cases hs1)
                have hdata := congrArg ByteArray.data (hp1.trans hp2.symm)
                rw [ByteArray.data_append, ByteArray.data_append] at hdata
                have ⟨hbEq, _⟩ := Array.append_inj hdata hszEq
                have hbeq : b1 = b2 := ByteArray.ext hbEq
                subst hbeq
                exact serialize_injective_of_wellFormed sound leftFits rightFits hs1 hs2
              · cases hp2
            · cases hp1
  | byteVector n =>
    cases leftFits with
    | byteVector hl =>
      cases rightFits with
      | byteVector hr =>
        simp only [merkleLayout8526, hl, bne_self_eq_false, Bool.false_eq_true, ite_false,
          pure, Except.pure, Except.ok.injEq] at first
        simp only [merkleLayout8526, hr, bne_self_eq_false, Bool.false_eq_true, ite_false,
          pure, Except.pure, Except.ok.injEq] at second
        have h := first.trans second.symm
        simp only [MerkleLayout.packing, MerkleLayout.mk.injEq, Leaves.packed.injEq] at h
        exact congrArg Value.bytes (packBytes40_injective (hl.trans hr.symm) h.1)
  | byteList lim =>
    cases leftFits with
    | byteList hl =>
      cases rightFits with
      | byteList hr =>
        simp only [merkleLayout8526, Nat.not_lt.mpr hl, Nat.not_lt.mpr hr, ite_false,
          bind, Except.bind] at first second
        cases hw1 : lengthWord40 _ with
        | error _ => rw [hw1] at first; cases first
        | ok w1 =>
          cases hw2 : lengthWord40 _ with
          | error _ => rw [hw2] at second; cases second
          | ok w2 =>
            rw [hw1] at first; dsimp only at first
            rw [hw2] at second; dsimp only at second
            simp only [pure, Except.pure, Except.ok.injEq] at first second
            have heq := first.trans second.symm
            simp only [MerkleLayout.packing, MerkleLayout.mk.injEq, Leaves.packed.injEq,
              Option.some.injEq] at heq
            obtain ⟨hpack, _, hwEq⟩ := heq
            have hlen : ByteArray.size _ = ByteArray.size _ :=
              lengthWord40_injective hw1 (hwEq ▸ hw2)
            exact congrArg Value.bytes (packBytes40_injective hlen hpack)
  | bitVector n =>
    cases leftFits with
    | bitVector hl =>
      cases rightFits with
      | bitVector hr =>
        simp only [merkleLayout8526, hl, bne_self_eq_false, Bool.false_eq_true, ite_false,
          pure, Except.pure, Except.ok.injEq] at first
        simp only [merkleLayout8526, hr, bne_self_eq_false, Bool.false_eq_true, ite_false,
          pure, Except.pure, Except.ok.injEq] at second
        have h := first.trans second.symm
        simp only [MerkleLayout.packing, MerkleLayout.mk.injEq, Leaves.packed.injEq] at h
        exact congrArg Value.bits (packBits40_injective (hl.trans hr.symm) h.1)
  | bitList lim =>
    cases leftFits with
    | bitList hl =>
      cases rightFits with
      | bitList hr =>
        simp only [merkleLayout8526, Nat.not_lt.mpr hl, Nat.not_lt.mpr hr, ite_false,
          bind, Except.bind] at first second
        cases hw1 : lengthWord40 _ with
        | error _ => rw [hw1] at first; cases first
        | ok w1 =>
          cases hw2 : lengthWord40 _ with
          | error _ => rw [hw2] at second; cases second
          | ok w2 =>
            rw [hw1] at first; dsimp only at first
            rw [hw2] at second; dsimp only at second
            simp only [pure, Except.pure, Except.ok.injEq] at first second
            have heq := first.trans second.symm
            simp only [MerkleLayout.packing, MerkleLayout.mk.injEq, Leaves.packed.injEq,
              Option.some.injEq] at heq
            obtain ⟨hpack, _, hwEq⟩ := heq
            have hlen : Array.size _ = Array.size _ :=
              lengthWord40_injective hw1 (hwEq ▸ hw2)
            exact congrArg Value.bits (packBits40_injective hlen hpack)
  | progressiveBitList lim =>
    cases leftFits with
    | progressiveBitList hl =>
      cases rightFits with
      | progressiveBitList hr =>
        simp only [merkleLayout8526, bind, Except.bind] at first second
        cases hb1 : boundCheck lim _ with
        | error _ => rw [hb1] at first; cases first
        | ok _ =>
          cases hb2 : boundCheck lim _ with
          | error _ => rw [hb2] at second; cases second
          | ok _ =>
            rw [hb1] at first; dsimp only at first
            rw [hb2] at second; dsimp only at second
            cases hw1 : lengthWord40 _ with
            | error _ => rw [hw1] at first; cases first
            | ok w1 =>
              cases hw2 : lengthWord40 _ with
              | error _ => rw [hw2] at second; cases second
              | ok w2 =>
                rw [hw1] at first; dsimp only at first
                rw [hw2] at second; dsimp only at second
                simp only [pure, Except.pure, Except.ok.injEq] at first second
                have heq := first.trans second.symm
                simp only [MerkleLayout.packing, MerkleLayout.mk.injEq, Leaves.packed.injEq,
                  Option.some.injEq] at heq
                obtain ⟨hpack, _, hwEq⟩ := heq
                have hlen : Array.size _ = Array.size _ :=
                  lengthWord40_injective hw1 (hwEq ▸ hw2)
                exact congrArg Value.bits (packBits40_injective hlen hpack)
  | vector elem n =>
    cases leftFits with
    | vector hl hxs =>
      cases rightFits with
      | vector hr hys =>
        simp only [merkleLayout8526, hl, hr, bne_self_eq_false, Bool.false_eq_true,
          ite_false] at first second
        exact congrArg Value.seq (sequenceLayout40_injective (wellFormed_vector sound)
          hxs hys (hl.trans hr.symm) first second)
  | list elem lim =>
    cases leftFits with
    | list hl hxs =>
      cases rightFits with
      | list hr hys =>
        simp only [merkleLayout8526, Nat.not_lt.mpr hl, Nat.not_lt.mpr hr, ite_false,
          bind, Except.bind] at first second
        cases hw1 : lengthWord40 _ with
        | error _ => rw [hw1] at first; cases first
        | ok w1 =>
          cases hw2 : lengthWord40 _ with
          | error _ => rw [hw2] at second; cases second
          | ok w2 =>
            rw [hw1] at first; dsimp only at first
            rw [hw2] at second; dsimp only at second
            have hwEq : w1 = w2 := by
              have h1 := (sequenceLayout40_widths first).2
              have h2 := (sequenceLayout40_widths second).2
              have := h1.symm.trans h2
              cases this; rfl
            subst hwEq
            exact congrArg Value.seq (sequenceLayout40_injective (wellFormed_list sound)
              hxs hys (lengthWord40_injective hw1 hw2) first second)
  | progressiveList elem lim =>
    cases leftFits with
    | progressiveList hl hxs =>
      cases rightFits with
      | progressiveList hr hys =>
        simp only [merkleLayout8526, bind, Except.bind] at first second
        cases hb1 : boundCheck lim _ with
        | error _ => rw [hb1] at first; cases first
        | ok _ =>
          cases hb2 : boundCheck lim _ with
          | error _ => rw [hb2] at second; cases second
          | ok _ =>
            rw [hb1] at first; dsimp only at first
            rw [hb2] at second; dsimp only at second
            cases hw1 : lengthWord40 _ with
            | error _ => rw [hw1] at first; cases first
            | ok w1 =>
              cases hw2 : lengthWord40 _ with
              | error _ => rw [hw2] at second; cases second
              | ok w2 =>
                rw [hw1] at first; dsimp only at first
                rw [hw2] at second; dsimp only at second
                have hwEq : w1 = w2 := by
                  have h1 := (sequenceLayout40_widths first).2
                  have h2 := (sequenceLayout40_widths second).2
                  have := h1.symm.trans h2
                  cases this; rfl
                subst hwEq
                exact congrArg Value.seq (sequenceLayout40_injective
                  (wellFormed_progressiveList sound) hxs hys (lengthWord40_injective hw1 hw2)
                  first second)
  | container _ fields =>
    cases leftFits with
    | container hl _ =>
      cases rightFits with
      | container hr _ =>
        simp only [merkleLayout8526, hl, bne_self_eq_false, Bool.false_eq_true, ite_false,
          pure, Except.pure, Except.ok.injEq] at first
        simp only [merkleLayout8526, hr, bne_self_eq_false, Bool.false_eq_true, ite_false,
          pure, Except.pure, Except.ok.injEq] at second
        have h := first.trans second.symm
        simp only [MerkleLayout.nesting, MerkleLayout.mk.injEq, Leaves.nested.injEq] at h
        have hzip := list_map_inj (fun _ _ e => Option.some.inj e) h.1
        exact congrArg Value.seq (zip_snd_inj hl hr hzip)
  | progressiveContainer active _ fields =>
    cases leftFits with
    | progressiveContainer hl _ =>
      cases rightFits with
      | progressiveContainer hr _ =>
        simp only [merkleLayout8526, bind, Except.bind] at first second
        cases hs1 : layoutSlots active fields _ with
        | error _ => rw [hs1] at first; cases first
        | ok sl1 =>
          cases hs2 : layoutSlots active fields _ with
          | error _ => rw [hs2] at second; cases second
          | ok sl2 =>
            rw [hs1] at first; dsimp only at first
            rw [hs2] at second; dsimp only at second
            cases hw : activeFieldsWord40 active with
            | error _ => rw [hw] at first; cases first
            | ok _ =>
              rw [hw] at first second; dsimp only at first second
              simp only [pure, Except.pure, Except.ok.injEq] at first second
              have hsl : sl1 = sl2 := by
                have h := first.trans second.symm; cases h; rfl
              subst hsl
              unfold layoutSlots at hs1 hs2
              simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at hs1
              simp only [hr, bne_self_eq_false, Bool.false_eq_true, ite_false] at hs2
              split at hs1
              · cases hs1
              · split at hs2
                · cases hs2
                · have hzip : fields.zip _ = fields.zip _ :=
                    (placeSlots_fields hs1).symm.trans (placeSlots_fields hs2)
                  exact congrArg Value.seq (zip_snd_inj hl hr hzip)
  | compatibleUnion sels opts =>
    cases leftFits with
    | compatibleUnion _ hlook1 _ =>
      cases rightFits with
      | compatibleUnion _ hlook2 _ =>
        simp only [merkleLayout8526, hlook1, hlook2, bind, Except.bind] at first second
        cases hw1 : selectorWord40 _ with
        | error _ => rw [hw1] at first; cases first
        | ok w1 =>
          cases hw2 : selectorWord40 _ with
          | error _ => rw [hw2] at second; cases second
          | ok w2 =>
            rw [hw1] at first; dsimp only at first
            rw [hw2] at second; dsimp only at second
            simp only [pure, Except.pure, Except.ok.injEq] at first second
            have heq := first.trans second.symm
            simp only [MerkleLayout.nesting, MerkleLayout.mk.injEq, Leaves.nested.injEq,
              List.cons.injEq, Option.some.injEq, Prod.mk.injEq, and_true] at heq
            obtain ⟨⟨_, hval⟩, _, hwEq⟩ := heq
            have hsel := selectorWord40_injective hw1 (hwEq ▸ hw2)
            exact congrArg₂ Value.union hsel hval

/-- Helper: equal `sequenceLayout40` shapes for equal-length sequences. -/
private theorem sequenceLayout40_shapes {elem : Desc} {xs ys : List Value}
    {pos : Option Nat} {m1 m2 : Option Bytes} {first second : MerkleLayout}
    (hlen : xs.length = ys.length)
    (h1 : sequenceLayout40 elem xs pos m1 = .ok first)
    (h2 : sequenceLayout40 elem ys pos m2 = .ok second) :
    first.limit = second.limit ∧
    first.leaves.count = second.leaves.count ∧
    (∀ p1 p2, first.leaves = .packed p1 → second.leaves = .packed p2 → p1.size = p2.size) ∧
    (∀ n1 n2, first.leaves = .nested n1 → second.leaves = .nested n2 →
      n1.length = n2.length ∧
      ∀ i (i1 : i < n1.length) (i2 : i < n2.length),
        (n1[i]'i1 = none ∧ n2[i]'i2 = none) ∨
        ∃ child a b, n1[i]'i1 = some (child, a) ∧ n2[i]'i2 = some (child, b)) ∧
    (match first.leaves, second.leaves with
      | .packed _, .packed _ | .nested _, .nested _ => True
      | _, _ => False) := by
  unfold sequenceLayout40 at h1 h2
  split at h1
  · rename_i hbasic
    simp only [hbasic, ite_true, bind, Except.bind] at h2
    simp only [bind, Except.bind] at h1
    cases hp1 : packBasic40 elem xs with
    | error _ => rw [hp1] at h1; cases h1
    | ok ch1 =>
      cases hp2 : packBasic40 elem ys with
      | error _ => rw [hp2] at h2; cases h2
      | ok ch2 =>
        rw [hp1] at h1; dsimp only at h1
        rw [hp2] at h2; dsimp only at h2
        have hsz : ch1.size = ch2.size := by
          have hit : ∃ n, itemsPerChunk40 elem = .ok n := by
            unfold packBasic40 at hp1
            cases hi : itemsPerChunk40 elem with
            | error _ => simp [hi, bind, Except.bind] at hp1
            | ok n => exact ⟨n, rfl⟩
          obtain ⟨n, hn⟩ := hit
          rw [packBasic40_size hn hp1, packBasic40_size hn hp2, hlen]
        cases pos with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
          subst h1; subst h2
          exact ⟨rfl, hsz, fun _ _ a b => (by cases a; cases b; exact hsz),
            fun _ _ a _ => (by cases a), trivial⟩
        | some c =>
          cases hc : chunksForBasic40 elem c with
          | error _ => simp [hc, Functor.map, Except.map] at h1
          | ok cap =>
            simp only [hc, Functor.map, Except.map, pure, Except.pure, Except.ok.injEq] at h1 h2
            subst h1; subst h2
            exact ⟨rfl, hsz, fun _ _ a b => (by cases a; cases b; exact hsz),
              fun _ _ a _ => (by cases a), trivial⟩
  · rename_i hnb
    simp only [pure, Except.pure, Except.ok.injEq] at h1
    simp only [hnb, Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq] at h2
    cases h1; cases h2
    refine ⟨rfl, by simp [MerkleLayout.nesting, Leaves.count, hlen],
      fun _ _ a _ => (by cases a), ?_, trivial⟩
    intro n1 n2 hn1 hn2
    cases hn1; cases hn2
    refine ⟨by simp [hlen], fun i i1 i2 => .inr ⟨elem, xs[i]'(by simpa using i1),
      ys[i]'(by simpa using i2), by simp, by simp⟩⟩

/-- Convert `placeSlots_shapes` equality on option-type projections into slotwise alignment. -/
private theorem slots_of_option_map_eq {n1 n2 : List (Option (Desc × Value))}
    (h : n1.map (Option.map Prod.fst) = n2.map (Option.map Prod.fst)) :
    n1.length = n2.length ∧
    ∀ i (i1 : i < n1.length) (i2 : i < n2.length),
      (n1[i]'i1 = none ∧ n2[i]'i2 = none) ∨
      ∃ child a b, n1[i]'i1 = some (child, a) ∧ n2[i]'i2 = some (child, b) := by
  have hlen : n1.length = n2.length := by
    have := congrArg List.length h
    simpa using this
  refine ⟨hlen, fun i i1 i2 => ?_⟩
  have hget : (n1.map (Option.map Prod.fst))[i]'(by simpa using i1) =
      (n2.map (Option.map Prod.fst))[i]'(by simpa using i2) := by
    simp [h]
  simp only [List.getElem_map] at hget
  cases hx : n1[i]'i1 with
  | none =>
    cases hy : n2[i]'i2 with
    | none => exact .inl ⟨rfl, rfl⟩
    | some p => rw [hx, hy] at hget; cases hget
  | some p =>
    cases hy : n2[i]'i2 with
    | none => rw [hx, hy] at hget; cases hget
    | some q =>
      rw [hx, hy] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      cases q; simp only at hget; subst hget; exact .inr ⟨p.1, p.2, _, rfl, rfl⟩

/-- `packBits40` output chunk count depends only on the bit count. -/
private theorem packBits40_size_eq {d1 d2 : Array Bool} (hlen : d1.size = d2.size) :
    (packBits40 d1).size = (packBits40 d2).size := by
  unfold packBits40 packBytes40
  by_cases h0 : d1.size = 0
  · have he1 : d1.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr h0
    have he2 : d2.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr (hlen.symm.trans h0)
    simp [he1, he2]
  · have hne1 : d1.isEmpty = false := by
      cases h : d1.isEmpty
      · rfl
      · exact absurd (Array.isEmpty_iff_size_eq_zero.mp h) h0
    have hne2 : d2.isEmpty = false := by
      cases h : d2.isEmpty
      · rfl
      · exact absurd (hlen.trans (Array.isEmpty_iff_size_eq_zero.mp h)) h0
    have hpb : ∀ (d : Array Bool) (k : Nat), (packBits d k).size = k := fun d k => by
      simp [packBits, ByteArray.size]
    simp only [hne1, hne2, Bool.false_eq_true, ite_false, Array.size_ofFn, hpb, hlen]

/-- Equal mix-in words under one type align capacities, leaf counts, kinds, and slot types. -/
theorem merkleLayout8526_shapes {shape : Desc} {left right : Value}
    {first second : MerkleLayout}
    (laid : merkleLayout8526 shape left = .ok first)
    (otherLaid : merkleLayout8526 shape right = .ok second)
    (sameMixin : first.mixin = second.mixin) :
    first.limit = second.limit ∧
    first.leaves.count = second.leaves.count ∧
    (∀ p1 p2, first.leaves = .packed p1 → second.leaves = .packed p2 → p1.size = p2.size) ∧
    (∀ n1 n2, first.leaves = .nested n1 → second.leaves = .nested n2 →
      n1.length = n2.length ∧
      ∀ i (i1 : i < n1.length) (i2 : i < n2.length),
        (n1[i]'i1 = none ∧ n2[i]'i2 = none) ∨
        ∃ child a b, n1[i]'i1 = some (child, a) ∧ n2[i]'i2 = some (child, b)) ∧
    (match first.leaves, second.leaves with
      | .packed _, .packed _ | .nested _, .nested _ => True
      | _, _ => False) := by
  cases shape with
  | bool | uint _ =>
    unfold merkleLayout8526 fixedLeaf40 at laid otherLaid
    simp only [bind, Except.bind] at laid otherLaid
    cases hs1 : serialize _ left with
    | error _ => rw [hs1] at laid; cases laid
    | ok b1 =>
      cases hs2 : serialize _ right with
      | error _ => rw [hs2] at otherLaid; cases otherLaid
      | ok b2 =>
        rw [hs1] at laid; dsimp only at laid
        rw [hs2] at otherLaid; dsimp only at otherLaid
        cases hp1 : padToChunk40 b1 with
        | error _ => rw [hp1] at laid; cases laid
        | ok _ =>
          cases hp2 : padToChunk40 b2 with
          | error _ => rw [hp2] at otherLaid; cases otherLaid
          | ok _ =>
            rw [hp1] at laid; dsimp only at laid
            rw [hp2] at otherLaid; dsimp only at otherLaid
            simp only [pure, Except.pure, Except.ok.injEq] at laid otherLaid
            subst laid; subst otherLaid
            exact ⟨rfl, rfl, fun _ _ a b => (by cases a; cases b; rfl),
              fun _ _ a _ => (by cases a), trivial⟩
  | byteVector n =>
    cases left with
    | bytes d1 =>
      cases right with
      | bytes d2 =>
        simp only [merkleLayout8526, bind, Except.bind] at laid otherLaid
        split at laid
        · cases laid
        · split at otherLaid
          · cases otherLaid
          · rename_i hl hr
            cases laid; cases otherLaid
            have hlen : d1.size = d2.size := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl hr; omega
            have hsz : (packBytes40 d1).size = (packBytes40 d2).size := by
              simp [packBytes40, hlen]
            exact ⟨rfl, hsz, fun _ _ a b => (by cases a; cases b; exact hsz),
              fun _ _ a _ => (by cases a), trivial⟩
      | _ => simp [merkleLayout8526] at otherLaid
    | _ => simp [merkleLayout8526] at laid
  | byteList lim =>
    cases left with
    | bytes d1 =>
      cases right with
      | bytes d2 =>
        simp only [merkleLayout8526, bind, Except.bind] at laid otherLaid
        split at laid
        · cases laid
        · split at otherLaid
          · cases otherLaid
          · cases hw1 : lengthWord40 d1.size with
            | error _ => rw [hw1] at laid; cases laid
            | ok w1 =>
              cases hw2 : lengthWord40 d2.size with
              | error _ => rw [hw2] at otherLaid; cases otherLaid
              | ok w2 =>
                rw [hw1] at laid; dsimp only at laid
                rw [hw2] at otherLaid; dsimp only at otherLaid
                cases laid; cases otherLaid
                have hwEq : w1 = w2 := Option.some.inj sameMixin
                have hlen : d1.size = d2.size := lengthWord40_injective hw1 (hwEq ▸ hw2)
                have hsz : (packBytes40 d1).size = (packBytes40 d2).size := by
                  simp [packBytes40, hlen]
                exact ⟨rfl, hsz, fun _ _ a b => (by cases a; cases b; exact hsz),
                  fun _ _ a _ => (by cases a), trivial⟩
      | _ => simp [merkleLayout8526] at otherLaid
    | _ => simp [merkleLayout8526] at laid
  | bitVector n =>
    cases left with
    | bits d1 =>
      cases right with
      | bits d2 =>
        simp only [merkleLayout8526, bind, Except.bind] at laid otherLaid
        split at laid
        · cases laid
        · split at otherLaid
          · cases otherLaid
          · rename_i hl hr
            cases laid; cases otherLaid
            have hlen : d1.size = d2.size := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl hr; omega
            have hsz : (packBits40 d1).size = (packBits40 d2).size := packBits40_size_eq hlen
            exact ⟨rfl, hsz, fun _ _ a b => (by cases a; cases b; exact hsz),
              fun _ _ a _ => (by cases a), trivial⟩
      | _ => simp [merkleLayout8526] at otherLaid
    | _ => simp [merkleLayout8526] at laid
  | bitList lim =>
    cases left with
    | bits d1 =>
      cases right with
      | bits d2 =>
        simp only [merkleLayout8526, bind, Except.bind] at laid otherLaid
        split at laid
        · cases laid
        · split at otherLaid
          · cases otherLaid
          · cases hw1 : lengthWord40 d1.size with
            | error _ => rw [hw1] at laid; cases laid
            | ok w1 =>
              cases hw2 : lengthWord40 d2.size with
              | error _ => rw [hw2] at otherLaid; cases otherLaid
              | ok w2 =>
                rw [hw1] at laid; dsimp only at laid
                rw [hw2] at otherLaid; dsimp only at otherLaid
                cases laid; cases otherLaid
                have hwEq : w1 = w2 := Option.some.inj sameMixin
                have hlen : d1.size = d2.size := lengthWord40_injective hw1 (hwEq ▸ hw2)
                have hsz : (packBits40 d1).size = (packBits40 d2).size := packBits40_size_eq hlen
                exact ⟨rfl, hsz, fun _ _ a b => (by cases a; cases b; exact hsz),
                  fun _ _ a _ => (by cases a), trivial⟩
      | _ => simp [merkleLayout8526] at otherLaid
    | _ => simp [merkleLayout8526] at laid
  | progressiveBitList lim =>
    cases left with
    | bits d1 =>
      cases right with
      | bits d2 =>
        simp only [merkleLayout8526, bind, Except.bind] at laid otherLaid
        cases hb1 : boundCheck lim d1.size with
        | error _ => rw [hb1] at laid; cases laid
        | ok _ =>
          cases hb2 : boundCheck lim d2.size with
          | error _ => rw [hb2] at otherLaid; cases otherLaid
          | ok _ =>
            rw [hb1] at laid; dsimp only at laid
            rw [hb2] at otherLaid; dsimp only at otherLaid
            cases hw1 : lengthWord40 d1.size with
            | error _ => rw [hw1] at laid; cases laid
            | ok w1 =>
              cases hw2 : lengthWord40 d2.size with
              | error _ => rw [hw2] at otherLaid; cases otherLaid
              | ok w2 =>
                rw [hw1] at laid; dsimp only at laid
                rw [hw2] at otherLaid; dsimp only at otherLaid
                cases laid; cases otherLaid
                have hwEq : w1 = w2 := Option.some.inj sameMixin
                have hlen : d1.size = d2.size := lengthWord40_injective hw1 (hwEq ▸ hw2)
                have hsz : (packBits40 d1).size = (packBits40 d2).size := packBits40_size_eq hlen
                exact ⟨rfl, hsz, fun _ _ a b => (by cases a; cases b; exact hsz),
                  fun _ _ a _ => (by cases a), trivial⟩
      | _ => simp [merkleLayout8526] at otherLaid
    | _ => simp [merkleLayout8526] at laid
  | vector elem n =>
    cases left with
    | seq xs1 =>
      cases right with
      | seq xs2 =>
        simp only [merkleLayout8526, bind, Except.bind] at laid otherLaid
        split at laid
        · cases laid
        · split at otherLaid
          · cases otherLaid
          · rename_i hl hr
            have hlen : xs1.length = xs2.length := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl hr; omega
            exact sequenceLayout40_shapes hlen laid otherLaid
      | _ => simp [merkleLayout8526] at otherLaid
    | _ => simp [merkleLayout8526] at laid
  | list elem lim =>
    cases left <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases right <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at otherLaid
    split at laid
    · cases laid
    · split at otherLaid
      · cases otherLaid
      · cases hw1 : lengthWord40 _ with
        | error _ => rw [hw1] at laid; cases laid
        | ok w1 =>
          cases hw2 : lengthWord40 _ with
          | error _ => rw [hw2] at otherLaid; cases otherLaid
          | ok w2 =>
            rw [hw1] at laid; dsimp only at laid
            rw [hw2] at otherLaid; dsimp only at otherLaid
            have hm1 := (sequenceLayout40_widths laid).2
            have hm2 := (sequenceLayout40_widths otherLaid).2
            have hwEq : w1 = w2 := Option.some.inj (hm1.symm.trans (sameMixin.trans hm2))
            exact sequenceLayout40_shapes (lengthWord40_injective hw1 (hwEq ▸ hw2)) laid otherLaid
  | progressiveList elem lim =>
    cases left <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases right <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at otherLaid
    cases hb1 : boundCheck lim _ with
    | error _ => rw [hb1] at laid; cases laid
    | ok _ =>
      cases hb2 : boundCheck lim _ with
      | error _ => rw [hb2] at otherLaid; cases otherLaid
      | ok _ =>
        rw [hb1] at laid; dsimp only at laid
        rw [hb2] at otherLaid; dsimp only at otherLaid
        cases hw1 : lengthWord40 _ with
        | error _ => rw [hw1] at laid; cases laid
        | ok w1 =>
          cases hw2 : lengthWord40 _ with
          | error _ => rw [hw2] at otherLaid; cases otherLaid
          | ok w2 =>
            rw [hw1] at laid; dsimp only at laid
            rw [hw2] at otherLaid; dsimp only at otherLaid
            have hm1 := (sequenceLayout40_widths laid).2
            have hm2 := (sequenceLayout40_widths otherLaid).2
            have hwEq : w1 = w2 := Option.some.inj (hm1.symm.trans (sameMixin.trans hm2))
            exact sequenceLayout40_shapes (lengthWord40_injective hw1 (hwEq ▸ hw2)) laid otherLaid
  | container _ fields =>
    cases left with
    | seq vs1 =>
      cases right with
      | seq vs2 =>
        simp only [merkleLayout8526, bind, Except.bind] at laid otherLaid
        split at laid
        · cases laid
        · split at otherLaid
          · cases otherLaid
          · rename_i hl hr
            cases laid; cases otherLaid
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl hr
            refine ⟨rfl, by simp [MerkleLayout.nesting, Leaves.count, ← hl, ← hr],
              fun _ _ a _ => (by cases a), ?_, trivial⟩
            intro n1 n2 hn1 hn2
            cases hn1; cases hn2
            refine ⟨by simp [← hl, ← hr], fun i i1 i2 => ?_⟩
            have hf : i < fields.length := by simp [← hl] at i1; exact i1
            have hv1 : i < vs1.length := by omega
            have hv2 : i < vs2.length := by omega
            exact .inr ⟨fields[i]'hf, vs1[i]'hv1, vs2[i]'hv2, by simp, by simp⟩
      | _ => simp [merkleLayout8526] at otherLaid
    | _ => simp [merkleLayout8526] at laid
  | progressiveContainer active _ fields =>
    cases left with
    | seq vs1 =>
      cases right with
      | seq vs2 =>
        simp only [merkleLayout8526, bind, Except.bind] at laid otherLaid
        cases hs1 : layoutSlots active fields vs1 with
        | error _ => rw [hs1] at laid; cases laid
        | ok sl1 =>
          cases hs2 : layoutSlots active fields vs2 with
          | error _ => rw [hs2] at otherLaid; cases otherLaid
          | ok sl2 =>
            rw [hs1] at laid; dsimp only at laid
            rw [hs2] at otherLaid; dsimp only at otherLaid
            cases hw : activeFieldsWord40 active with
            | error _ => rw [hw] at laid; cases laid
            | ok _ =>
              rw [hw] at laid otherLaid; dsimp only at laid otherLaid
              cases laid; cases otherLaid
              unfold layoutSlots at hs1 hs2
              split at hs1; · cases hs1
              split at hs2; · cases hs2
              rename_i hl1 hl2
              dsimp only at hs1 hs2
              split at hs1; · cases hs1
              split at hs2; · cases hs2
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl1 hl2
              have htypes : (fields.zip vs1).map Prod.fst = (fields.zip vs2).map Prod.fst := by
                rw [List.map_fst_zip (by omega), List.map_fst_zip (by omega)]
              have halign := slots_of_option_map_eq (placeSlots_shapes htypes hs1 hs2)
              refine ⟨rfl, halign.1, fun _ _ a _ => (by cases a), ?_, trivial⟩
              intro n1 n2 hn1 hn2
              cases hn1; cases hn2
              exact halign
      | _ => simp [merkleLayout8526] at otherLaid
    | _ => simp [merkleLayout8526] at laid
  | compatibleUnion sels opts =>
    cases left <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at laid
    cases right <;> simp only [merkleLayout8526, bind, Except.bind, reduceCtorEq] at otherLaid
    cases hl1 : lookupOption sels opts _ with
    | error _ => rw [hl1] at laid; cases laid
    | ok ch1 =>
      cases hl2 : lookupOption sels opts _ with
      | error _ => rw [hl2] at otherLaid; cases otherLaid
      | ok ch2 =>
        rw [hl1] at laid; dsimp only at laid
        rw [hl2] at otherLaid; dsimp only at otherLaid
        cases hw1 : selectorWord40 _ with
        | error _ => rw [hw1] at laid; cases laid
        | ok w1 =>
          cases hw2 : selectorWord40 _ with
          | error _ => rw [hw2] at otherLaid; cases otherLaid
          | ok w2 =>
            rw [hw1] at laid; dsimp only at laid
            rw [hw2] at otherLaid; dsimp only at otherLaid
            cases laid; cases otherLaid
            have hwEq : w1 = w2 := Option.some.inj sameMixin
            have hsel := selectorWord40_injective hw1 (hwEq ▸ hw2)
            subst hsel
            have hch : ch1 = ch2 := Except.ok.inj (hl1.symm.trans hl2)
            subst hch
            refine ⟨rfl, rfl, fun _ _ a _ => (by cases a), ?_, trivial⟩
            intro n1 n2 hn1 hn2
            cases hn1; cases hn2
            refine ⟨rfl, fun i i1 i2 => ?_⟩
            have hi : i = 0 := by simp at i1; omega
            subst hi
            exact .inr ⟨ch1, _, _, rfl, rfl⟩

/-- Occupied nested slots of `merkleLayout8526` inherit well-formedness, `Fits`, and nesting. -/
theorem merkleLayout8526_child_props {shape : Desc} {value : Value} {layout : MerkleLayout}
    (sound : shape.wellFormed = .ok ()) (fits : Fits shape value)
    (laid : merkleLayout8526 shape value = .ok layout)
    {slots : List (Option (Desc × Value))} (hnested : layout.leaves = .nested slots)
    {child : Desc} {v : Value} (hmem : some (child, v) ∈ slots) :
    child.wellFormed = .ok () ∧ Fits child v ∧ child.nesting < shape.nesting := by
  have hseq : ∀ {elem : Desc} {xs : List Value} {pos : Option Nat} {m : Option Bytes},
      elem.wellFormed = .ok () → (∀ x ∈ xs, Fits elem x) →
      sequenceLayout40 elem xs pos m = .ok layout →
      child.wellFormed = .ok () ∧ Fits child v ∧ child = elem := by
    intro elem xs pos m hwf hxs hsl
    unfold sequenceLayout40 at hsl
    split at hsl
    · simp only [bind, Except.bind] at hsl
      cases hp : packBasic40 elem xs with
      | error _ => rw [hp] at hsl; cases hsl
      | ok _ =>
        rw [hp] at hsl; dsimp only at hsl
        cases pos with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at hsl
          subst hsl; cases hnested
        | some c =>
          cases hc : chunksForBasic40 elem c with
          | error _ => simp [hc, Functor.map, Except.map] at hsl
          | ok _ =>
            simp only [hc, Functor.map, Except.map, pure, Except.pure, Except.ok.injEq] at hsl
            subst hsl; cases hnested
    · simp only [pure, Except.pure, Except.ok.injEq] at hsl
      subst hsl
      simp only [MerkleLayout.nesting, Leaves.nested.injEq] at hnested
      subst hnested
      simp only [List.mem_map, Option.some.injEq, Prod.mk.injEq] at hmem
      obtain ⟨x, hx, rfl, rfl⟩ := hmem
      exact ⟨hwf, hxs x hx, rfl⟩
  cases fits with
  | bool _ | uint _ =>
    unfold merkleLayout8526 fixedLeaf40 at laid
    simp only [bind, Except.bind] at laid
    cases hs : serialize _ _ with
    | error _ => rw [hs] at laid; cases laid
    | ok b =>
      rw [hs] at laid; dsimp only at laid
      cases hp : padToChunk40 b with
      | error _ => rw [hp] at laid; cases laid
      | ok _ => rw [hp] at laid; dsimp only at laid; cases laid; cases hnested
  | byteVector hl | bitVector hl =>
    simp only [merkleLayout8526, hl, bne_self_eq_false, Bool.false_eq_true, ite_false,
      pure, Except.pure, Except.ok.injEq] at laid
    subst laid; cases hnested
  | byteList hl | bitList hl =>
    simp only [merkleLayout8526, Nat.not_lt.mpr hl, ite_false, bind, Except.bind] at laid
    cases hw : lengthWord40 _ with
    | error _ => rw [hw] at laid; cases laid
    | ok _ => rw [hw] at laid; dsimp only at laid; cases laid; cases hnested
  | progressiveBitList _ =>
    simp only [merkleLayout8526, bind, Except.bind] at laid
    cases hb : boundCheck _ _ with
    | error _ => rw [hb] at laid; cases laid
    | ok _ =>
      rw [hb] at laid; dsimp only at laid
      cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok _ => rw [hw] at laid; dsimp only at laid; cases laid; cases hnested
  | vector hl hxs =>
    simp only [merkleLayout8526, hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at laid
    obtain ⟨hwf, hfv, rfl⟩ := hseq (wellFormed_vector sound) hxs laid
    exact ⟨hwf, hfv, by simp [Desc.nesting]⟩
  | list hl hxs =>
    simp only [merkleLayout8526, Nat.not_lt.mpr hl, ite_false, bind, Except.bind] at laid
    cases hw : lengthWord40 _ with
    | error _ => rw [hw] at laid; cases laid
    | ok _ =>
      rw [hw] at laid; dsimp only at laid
      obtain ⟨hwf, hfv, rfl⟩ := hseq (wellFormed_list sound) hxs laid
      exact ⟨hwf, hfv, by simp [Desc.nesting]⟩
  | progressiveList _ hxs =>
    simp only [merkleLayout8526, bind, Except.bind] at laid
    cases hb : boundCheck _ _ with
    | error _ => rw [hb] at laid; cases laid
    | ok _ =>
      rw [hb] at laid; dsimp only at laid
      cases hw : lengthWord40 _ with
      | error _ => rw [hw] at laid; cases laid
      | ok _ =>
        rw [hw] at laid; dsimp only at laid
        obtain ⟨hwf, hfv, rfl⟩ := hseq (wellFormed_progressiveList sound) hxs laid
        exact ⟨hwf, hfv, by simp [Desc.nesting]⟩
  | container hl heach =>
    rename_i names fields values
    simp only [merkleLayout8526, hl, bne_self_eq_false, Bool.false_eq_true, ite_false,
      pure, Except.pure, Except.ok.injEq] at laid
    subst laid
    simp only [MerkleLayout.nesting, Leaves.nested.injEq] at hnested
    subst hnested
    simp only [List.mem_map, Option.some.injEq] at hmem
    obtain ⟨pair, hpair, hpeq⟩ := hmem
    subst hpeq
    have hcmem : child ∈ fields := List.of_mem_zip hpair |>.1
    exact ⟨allWellFormed_mem (wellFormed_container sound) child hcmem, heach _ hpair,
      Nat.lt_succ_of_le (nesting_le_deepest child fields hcmem)⟩
  | progressiveContainer hl heach =>
    rename_i active names fields values
    simp only [merkleLayout8526, bind, Except.bind] at laid
    cases hs : layoutSlots active fields values with
    | error _ => rw [hs] at laid; cases laid
    | ok sl =>
      rw [hs] at laid; dsimp only at laid
      cases hw : activeFieldsWord40 active with
      | error _ => rw [hw] at laid; cases laid
      | ok _ =>
        rw [hw] at laid; dsimp only at laid
        cases laid
        simp only [MerkleLayout.nesting, Leaves.nested.injEq] at hnested
        subst hnested
        unfold layoutSlots at hs
        simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at hs
        split at hs
        · cases hs
        · have hpair : (child, v) ∈ fields.zip values :=
            placeSlots_fields hs ▸ List.mem_filterMap.mpr ⟨_, hmem, rfl⟩
          have hcmem : child ∈ fields := (List.of_mem_zip hpair).1
          exact ⟨allWellFormed_mem (wellFormed_progressiveContainer sound) child hcmem,
            heach _ hpair, Nat.lt_succ_of_le (nesting_le_deepest child fields hcmem)⟩
  | @compatibleUnion sels opts sel opt data _ hlook hinner =>
    simp only [merkleLayout8526, hlook, bind, Except.bind] at laid
    cases hw : selectorWord40 sel with
    | error _ => rw [hw] at laid; cases laid
    | ok _ =>
      rw [hw] at laid; dsimp only at laid
      cases laid
      simp only [MerkleLayout.nesting, Leaves.nested.injEq] at hnested
      subst hnested
      simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      have hcmem : child ∈ opts := lookupOption_mem hlook
      exact ⟨allWellFormed_mem (wellFormed_union sound) child hcmem, hinner,
        Nat.lt_succ_of_le (nesting_le_deepest child opts hcmem)⟩

end EthLib.Serialization.Ssz.Eip8526
