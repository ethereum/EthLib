module

public import EthLib.Serialization.Proofs.Ssz.Eip8526.Layout

/-!
# Proofs: EIP-8526 constructive collision resistance

Equal EIP-8526 SHAKE256/320 roots either identify equal values or expose an 80-byte collision.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

open CommitmentTree

/-- Extracting `[0, xs.size)` from an array returns the whole array. -/
private theorem array_extract_full {α : Type} (xs : Array α) : xs.extract 0 xs.size = xs := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

/-- Membership inside `progressiveWindows` stays inside the input list. -/
private theorem progressiveWindows_mem {α : Type} (xs : List α) (k : Nat) (w : List α × Nat)
    (hw : w ∈ progressiveWindows xs k) : ∀ t ∈ w.1, t ∈ xs := by
  induction xs, k using progressiveWindows.induct with
  | case1 xs k hempty =>
    rw [progressiveWindows] at hw
    simp [hempty] at hw
  | case2 xs k hne ih =>
    intro t ht
    cases xs with
    | nil => simp at hne
    | cons xh xt =>
      rw [progressiveWindows_cons] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact List.mem_of_mem_take ht
      · exact List.mem_of_mem_drop (ih hw' t ht)

/-- Completeness of `progressiveTree40` from completeness of its input list. -/
private theorem progressiveTree40_complete (ts : List CommitmentTree) (lvl : Nat)
    (hall : ∀ t ∈ ts, Complete40 t) : Complete40 (progressiveTree40 ts lvl) := by
  unfold progressiveTree40
  have hwin : ∀ (ws : List (List CommitmentTree × Nat)),
      (∀ w ∈ ws, ∀ t ∈ w.1, Complete40 t) →
      Complete40 ((ws.map fun (w, k) =>
        perfectTrees40 (depthFor (4 ^ k)) (paddedTrees40 w.toArray)).foldr
          .fork (.leaf zeroChunk40)) := by
    intro ws
    induction ws with
    | nil => intro _; exact zeroChunk40_size
    | cons hd tl ihw =>
      intro hws
      obtain ⟨w, k⟩ := hd
      refine ⟨perfectTrees40_complete _ _ (fun i _ => ?_),
        ihw (fun x hx => hws x (List.mem_cons_of_mem _ hx))⟩
      unfold paddedTrees40
      cases hget : w.toArray[i]? with
      | none => exact zeroChunk40_size
      | some t =>
        have hmem : t ∈ w := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
        exact hws (w, k) List.mem_cons_self t hmem
  exact hwin (progressiveWindows ts lvl)
    (fun w hw t ht => hall t (progressiveWindows_mem ts lvl w hw t ht))

/-- Completeness descends from `perfectTrees40` to every in-range leaf. -/
private theorem perfectTrees40_complete_inv (d : Nat) (f : Nat → CommitmentTree)
    (hf : Complete40 (perfectTrees40 d f)) : ∀ k < 2 ^ d, Complete40 (f k) := by
  induction d generalizing f with
  | zero =>
    intro k hk
    have h0 : k = 0 := by omega
    subst h0
    exact hf
  | succ d ih =>
    intro k hk
    by_cases hlt : k < 2 ^ d
    · exact ih f hf.1 k hlt
    · have heq : (k - 2 ^ d) + 2 ^ d = k := by omega
      simpa [heq] using ih (fun j => f (j + 2 ^ d)) hf.2 (k - 2 ^ d)
        (by rw [Nat.pow_succ] at hk; omega)

/-- Completeness descends from `progressiveTree40` to every element of its input list. -/
private theorem progressiveTree40_complete_inv (xs : List CommitmentTree) (lvl : Nat)
    (hcx : Complete40 (progressiveTree40 xs lvl)) : ∀ t ∈ xs, Complete40 t := by
  induction xs using WellFounded.induction (measure List.length).wf generalizing lvl with
  | h xs ih =>
    intro t ht
    cases xs with
    | nil => cases ht
    | cons hd tl =>
      unfold progressiveTree40 at hcx
      rw [progressiveWindows_cons] at hcx
      simp only [List.map_cons, List.foldr_cons] at hcx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
      by_cases hin : idx < 4 ^ lvl
      · have hlt2 := Nat.lt_of_lt_of_le hin (le_two_pow_depthFor (4 ^ lvl))
        have hc := perfectTrees40_complete_inv (depthFor (4 ^ lvl)) _ hcx.1 idx hlt2
        have hti : idx < ((hd :: tl).take (4 ^ lvl)).length := by rw [List.length_take]; omega
        have hget : ((hd :: tl).take (4 ^ lvl)).toArray[idx]? = some ((hd :: tl)[idx]'hidx) := by
          rw [Array.getElem?_eq_getElem (by simpa using hti)]
          simp [List.getElem_take]
        simpa [paddedTrees40, hget] using hc
      · have hpos : 0 < 4 ^ lvl := Nat.pos_of_neZero _
        have hdropLt : ((hd :: tl).drop (4 ^ lvl)).length < (hd :: tl).length := by simp; omega
        have hmemDrop : (hd :: tl)[idx]'hidx ∈ (hd :: tl).drop (4 ^ lvl) := by
          rw [List.mem_iff_getElem]
          refine ⟨idx - 4 ^ lvl, by rw [List.length_drop]; omega, ?_⟩
          simp [List.getElem_drop, show 4 ^ lvl + (idx - 4 ^ lvl) = idx by omega]
        exact ih _ hdropLt (lvl + 1) hcx.2 _ hmemDrop

/-- Map a soundness induction hypothesis across nested layout slots. -/
private theorem mapM_slot_sound {b : Nat}
    (ih : ∀ {shape : Desc} {value : Value} {root : Bytes},
      hashTreeRoot8526At b shape value = .ok root →
      ∃ tree, valueTree40At b shape value = .ok tree ∧
        Complete40 tree ∧ tree.root shake256_320 = root)
    (vs : List (Option (Desc × Value))) (rs : List Bytes)
    (hrs : vs.mapM (fun slot => match slot with
        | none => pure zeroChunk40
        | some (shape, value) => hashTreeRoot8526At b shape value) = .ok rs) :
    ∃ ts : List CommitmentTree,
      vs.mapM (fun slot => match slot with
        | none => pure (CommitmentTree.leaf zeroChunk40)
        | some (shape, value) => valueTree40At b shape value) = .ok ts ∧
      (∀ t ∈ ts, Complete40 t) ∧
      ts.map (CommitmentTree.root · shake256_320) = rs := by
  induction vs generalizing rs with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrs
    subst hrs
    exact ⟨[], rfl, fun _ h => (by cases h), rfl⟩
  | cons slot rest ihv =>
    simp only [List.mapM_cons, bind, Except.bind] at hrs
    cases slot with
    | none =>
      simp only [pure, Except.pure] at hrs
      split at hrs
      · cases hrs
      · rename_i rtail hrest
        simp only [Except.ok.injEq] at hrs
        subst hrs
        obtain ⟨ttail, hmt, hct, hrt⟩ := ihv rtail hrest
        refine ⟨.leaf zeroChunk40 :: ttail, ?_, ?_, ?_⟩
        · rw [List.mapM_cons]; dsimp only; rw [hmt]; rfl
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact zeroChunk40_size
          · exact hct t ht'
        · simp [CommitmentTree.root, hrt]
    | some sv =>
      obtain ⟨s, v⟩ := sv
      dsimp only at hrs
      cases hr1 : hashTreeRoot8526At b s v with
      | error _ => rw [hr1] at hrs; cases hrs
      | ok r1 =>
        rw [hr1] at hrs; dsimp only at hrs
        split at hrs
        · cases hrs
        · rename_i rtail hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hrs
          subst hrs
          obtain ⟨t1, ht1, hc1, hrt1⟩ := ih hr1
          obtain ⟨ttail, hmt, hct, hrt⟩ := ihv rtail hrest
          refine ⟨t1 :: ttail, ?_, ?_, ?_⟩
          · rw [List.mapM_cons]; dsimp only; rw [ht1, hmt]; rfl
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hc1
            · exact hct t ht'
          · simp [hrt1, hrt]

/-- Length and pointwise access for `mapM` building child commitment trees. -/
private theorem mapM_slot_trees {b : Nat}
    (xs : List (Option (Desc × Value))) (ys : List CommitmentTree)
    (h : xs.mapM (fun slot => match slot with
        | none => pure (CommitmentTree.leaf zeroChunk40)
        | some (shape, value) => valueTree40At b shape value) = .ok ys) :
    ys.length = xs.length ∧
    ∀ i (hi : i < xs.length) (hy : i < ys.length),
      match xs[i]'hi with
      | none => ys[i]'hy = .leaf zeroChunk40
      | some (s, v) => valueTree40At b s v = .ok (ys[i]'hy) := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i hi _ => (by simp at hi)⟩
  | cons x xs ihx =>
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases x with
    | none =>
      simp only [pure, Except.pure] at h
      split at h
      · cases h
      · rename_i t2 h2
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨hl, hg⟩ := ihx t2 h2
        refine ⟨by simp [hl], fun i hi hy => ?_⟩
        cases i with
        | zero => rfl
        | succ j => exact hg j (by simpa using hi) (by simpa using hy)
    | some sv =>
      dsimp only at h
      cases h1 : valueTree40At b sv.1 sv.2 with
      | error _ => rw [h1] at h; cases h
      | ok t1 =>
        rw [h1] at h; dsimp only at h
        split at h
        · cases h
        · rename_i t2 h2
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨hl, hg⟩ := ihx t2 h2
          refine ⟨by simp [hl], fun i hi hy => ?_⟩
          cases i with
          | zero => exact h1
          | succ j => exact hg j (by simpa using hi) (by simpa using hy)

/-- `layoutTrees40With` preserves leaf count. -/
private theorem layoutTrees40With_size {b : Nat} {layout : MerkleLayout}
    {trees : Array CommitmentTree}
    (h : layoutTrees40With (valueTree40At b) layout = .ok trees) :
    trees.size = layout.leaves.count := by
  unfold layoutTrees40With at h
  cases hl : layout.leaves with
  | packed ps =>
    rw [hl] at h
    cases h
    simp [Leaves.count]
  | nested vs =>
    rw [hl] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i ts hmap
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simpa [Leaves.count] using (mapM_slot_trees vs ts hmap).1

/-- `valueTree40At` produces a complete 40-byte tree whose root equals `hashTreeRoot8526At`. -/
theorem valueTree40At_sound (budget : Nat) :
    ∀ {shape : Desc} {value : Value} {root : Bytes},
      hashTreeRoot8526At budget shape value = .ok root →
      ∃ tree, valueTree40At budget shape value = .ok tree ∧
        Complete40 tree ∧ tree.root shake256_320 = root := by
  induction budget with
  | zero => intro _ _ _ h; simp [hashTreeRoot8526At] at h
  | succ b ih =>
    intro shape value root hroot
    simp only [hashTreeRoot8526At, bind, Except.bind] at hroot
    cases hlaid : merkleLayout8526 shape value with
    | error _ => rw [hlaid] at hroot; cases hroot
    | ok layout =>
      rw [hlaid] at hroot; dsimp only at hroot
      obtain ⟨hpackW, hmixW⟩ := merkleLayout8526_widths hlaid
      cases hch : layoutChunksWith40 (hashTreeRoot8526At b) layout with
      | error _ => rw [hch] at hroot; cases hroot
      | ok chunks =>
        rw [hch] at hroot; dsimp only at hroot
        have htrees : ∃ trees, layoutTrees40With (valueTree40At b) layout = .ok trees ∧
            (∀ t ∈ trees.toList, Complete40 t) ∧
            trees.map (CommitmentTree.root · shake256_320) = chunks := by
          unfold layoutChunksWith40 at hch
          unfold layoutTrees40With
          cases hl : layout.leaves with
          | packed ps =>
            rw [hl] at hch
            simp only [Leaves.count, Option.getD_none, array_extract_full, pure, Except.pure,
              Except.ok.injEq] at hch
            subst hch
            refine ⟨ps.map .leaf, rfl, ?_, ?_⟩
            · intro t ht
              rw [Array.toList_map, List.mem_map] at ht
              obtain ⟨c, hc, rfl⟩ := ht
              exact hpackW ps hl c hc
            · have hid : ((fun x => x.root shake256_320) ∘ CommitmentTree.leaf) = id := rfl
              rw [Array.map_map, hid, Array.map_id]
          | nested vals =>
            rw [hl] at hch
            simp only [Leaves.count, Option.getD_none, List.drop_zero, Nat.sub_zero,
              List.take_length, bind, Except.bind] at hch
            split at hch
            · cases hch
            · rename_i roots hmap
              simp only [pure, Except.pure, Except.ok.injEq] at hch
              subst hch
              obtain ⟨ts, hts, hcts, hrts⟩ := mapM_slot_sound ih vals roots hmap
              refine ⟨ts.toArray, ?_, ?_, ?_⟩
              · dsimp only; erw [hts]; rfl
              · simpa using hcts
              · simp [hrts]
        obtain ⟨trees, htr, hcompT, hmapT⟩ := htrees
        have hcontent : ∃ cRoot cTree,
            (match layout.mixin with
              | none => pure cRoot
              | some word => pure (mixIn40 cRoot word) : Except Err Bytes) = .ok root ∧
            valueTree40At (b + 1) shape value = .ok (withMixin40 cTree layout.mixin) ∧
            Complete40 cTree ∧ cTree.root shake256_320 = cRoot := by
          cases hlim : layout.limit with
          | none =>
            rw [hlim] at hroot
            refine ⟨merkleizeProgressiveUnchecked40 chunks.toList,
              progressiveTree40 trees.toList, ?_, ?_,
              progressiveTree40_complete trees.toList 0 hcompT, ?_⟩
            · cases hm : layout.mixin <;> rw [hm] at hroot <;> simpa [pure, Except.pure] using hroot
            · simp [valueTree40At, hlaid, htr, hlim, bind, Except.bind, pure, Except.pure]
            · rw [progressiveTree40_root, ← hmapT]
              simp
          | some cap =>
            rw [hlim] at hroot
            unfold merkleizeBoundedUnchecked40 at hroot
            have hsz : chunks.size = trees.size := by rw [← hmapT, Array.size_map]
            by_cases hlt : cap < trees.size
            · simp [hlt, hsz, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hroot
            · have hbound_comp : Complete40 (boundedTree40 trees cap) := by
                apply perfectTrees40_complete
                intro i _
                unfold paddedTrees40
                cases hget : trees[i]? with
                | none => exact zeroChunk40_size
                | some t => exact hcompT t (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget))
              refine ⟨subtreeAt40 chunks (depthFor cap) 0, boundedTree40 trees cap, ?_, ?_,
                hbound_comp, ?_⟩
              · simp only [hlt, hsz, ite_false, bind, Except.bind, pure, Except.pure] at hroot
                cases hm : layout.mixin <;>
                  rw [hm] at hroot <;> simpa [pure, Except.pure] using hroot
              · simp [valueTree40At, hlaid, htr, hlim, hlt, bind, Except.bind, pure, Except.pure]
              · rw [boundedTree40_root, hmapT]
        obtain ⟨cRoot, cTree, hroot', hval, hcComp, hcEq⟩ := hcontent
        refine ⟨withMixin40 cTree layout.mixin, hval, ?_, ?_⟩
        · cases hmix : layout.mixin with
          | none => exact hcComp
          | some w => exact ⟨hcComp, hmixW w hmix⟩
        · cases hmix : layout.mixin with
          | none =>
            simp only [hmix, pure, Except.pure, Except.ok.injEq] at hroot'
            subst hroot'
            exact hcEq
          | some w =>
            simp only [hmix, pure, Except.pure, Except.ok.injEq] at hroot'
            subst hroot'
            rw [withMixin40, root_fork_shake256_320, CommitmentTree.root, mixIn40, hcEq]

/-- Unpack one step of `valueTree40At (b + 1)` into its layout, child trees, and content tree. -/
private theorem valueTree40At_view {b : Nat} {shape : Desc} {value : Value} {tree : CommitmentTree}
    (h : valueTree40At (b + 1) shape value = .ok tree) :
    ∃ layout trees content,
      merkleLayout8526 shape value = .ok layout ∧
      layoutTrees40With (valueTree40At b) layout = .ok trees ∧
      (match layout.limit with
        | none => content = progressiveTree40 trees.toList
        | some cap => trees.size ≤ cap ∧ content = boundedTree40 trees cap) ∧
      tree = withMixin40 content layout.mixin := by
  simp only [valueTree40At, bind, Except.bind] at h
  cases hlaid : merkleLayout8526 shape value with
  | error _ => rw [hlaid] at h; cases h
  | ok layout =>
    rw [hlaid] at h; dsimp only at h
    cases htrees : layoutTrees40With (valueTree40At b) layout with
    | error _ => rw [htrees] at h; cases h
    | ok trees =>
      rw [htrees] at h; dsimp only at h
      cases hlim : layout.limit with
      | none =>
        rw [hlim] at h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨layout, trees, progressiveTree40 trees.toList, rfl, htrees, by simp [hlim], h.symm⟩
      | some cap =>
        rw [hlim] at h; dsimp only at h
        split at h
        · cases h
        · rename_i hle
          simp only [pure, Except.pure, Except.ok.injEq] at h
          exact ⟨layout, trees, boundedTree40 trees cap, rfl, htrees,
            by simp [hlim, Nat.le_of_not_lt hle], h.symm⟩

/-- Without a collision between their traces, equal EIP-8526 roots force equal values. -/
theorem valueTree40At_eq_of_noCollision (budget : Nat) :
    ∀ {shape : Desc} {left right : Value} {first second : CommitmentTree},
      shape.nesting ≤ budget →
      shape.wellFormed = .ok () →
      Fits shape left →
      Fits shape right →
      valueTree40At budget shape left = .ok first →
      valueTree40At budget shape right = .ok second →
      Complete40 first →
      Complete40 second →
      NoCollision40 first second →
      first.root shake256_320 = second.root shake256_320 →
      left = right := by
  induction budget with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [valueTree40At] at h
  | succ b ih =>
    intro shape left right first second enough sound lFits rFits
      lTrace rTrace lComp rComp clean same
    obtain ⟨lLayout, lTrees, lContent, hlaidL, htreesL, hcontL, rfl⟩ := valueTree40At_view lTrace
    obtain ⟨rLayout, rTrees, rContent, hlaidR, htreesR, hcontR, rfl⟩ := valueTree40At_view rTrace
    have hmixPres := merkleLayout8526_mixin_presence hlaidL hlaidR
    obtain ⟨hMixEq, hContRootEq⟩ := withMixin40_comparison hmixPres lComp rComp clean same
    have hContClean := noCollision40_of_withMixin clean
    have hContCompL : Complete40 lContent := by
      cases h : lLayout.mixin with
      | none => rw [h] at lComp; exact lComp
      | some _ => rw [h] at lComp; exact lComp.1
    have hContCompR : Complete40 rContent := by
      cases h : rLayout.mixin with
      | none => rw [h] at rComp; exact rComp
      | some _ => rw [h] at rComp; exact rComp.1
    obtain ⟨hLimEq, hCountEq, hPackSz, hNestShape, hKindMatch⟩ :=
      merkleLayout8526_shapes hlaidL hlaidR hMixEq
    have hTreesSz : lTrees.size = rTrees.size := by
      rw [layoutTrees40With_size htreesL, layoutTrees40With_size htreesR, hCountEq]
    have hTreePair : ∀ i (h1 : i < lTrees.size) (h2 : i < rTrees.size),
        (lTrees[i]'h1).root shake256_320 = (rTrees[i]'h2).root shake256_320 ∧
        NoCollision40 (lTrees[i]'h1) (rTrees[i]'h2) ∧
        Complete40 (lTrees[i]'h1) ∧ Complete40 (rTrees[i]'h2) := by
      cases hlim : lLayout.limit with
      | none =>
        have hlimR : rLayout.limit = none := hLimEq.symm.trans hlim
        rw [hlim] at hcontL; rw [hlimR] at hcontR
        subst hcontL; subst hcontR
        have hprog := progressiveTree40_eq_of_noCollision (by simpa using hTreesSz)
          hContCompL hContCompR hContClean hContRootEq
        intro i h1 h2
        obtain ⟨hr, hnc⟩ := hprog i h1 h2
        exact ⟨hr, hnc,
          progressiveTree40_complete_inv lTrees.toList 0 hContCompL _
            (Array.mem_toList_iff.mpr (Array.getElem_mem h1)),
          progressiveTree40_complete_inv rTrees.toList 0 hContCompR _
            (Array.mem_toList_iff.mpr (Array.getElem_mem h2))⟩
      | some cap =>
        have hlimR : rLayout.limit = some cap := hLimEq.symm.trans hlim
        rw [hlim] at hcontL; rw [hlimR] at hcontR
        obtain ⟨hleL, hEqL⟩ := hcontL
        obtain ⟨hleR, hEqR⟩ := hcontR
        subst hEqL; subst hEqR
        have hperf := perfectTrees40_eq_of_noCollision (depthFor cap)
          hContCompL hContCompR hContClean hContRootEq
        intro i h1 h2
        have hlt2 : i < 2 ^ depthFor cap :=
          Nat.lt_of_lt_of_le (by omega) (le_two_pow_depthFor cap)
        obtain ⟨hr, hnc⟩ := hperf i hlt2
        have hcL := perfectTrees40_complete_inv (depthFor cap) _ hContCompL i hlt2
        have hcR := perfectTrees40_complete_inv (depthFor cap) _ hContCompR i hlt2
        simp only [paddedTrees40, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
          Option.getD_some] at hr hnc hcL hcR
        exact ⟨hr, hnc, hcL, hcR⟩
    have hLeavesEq : lLayout.leaves = rLayout.leaves := by
      cases hlL : lLayout.leaves with
      | packed ps1 =>
        cases hlR : rLayout.leaves with
        | nested _ => rw [hlL, hlR] at hKindMatch; exact False.elim hKindMatch
        | packed ps2 =>
          unfold layoutTrees40With at htreesL htreesR
          rw [hlL] at htreesL; rw [hlR] at htreesR
          cases htreesL; cases htreesR
          apply congrArg Leaves.packed
          apply Array.ext
          · exact hPackSz ps1 ps2 hlL hlR
          · intro i h1 h2
            have hpair := hTreePair i (by simpa using h1) (by simpa using h2)
            simpa [CommitmentTree.root] using hpair.1
      | nested ns1 =>
        cases hlR : rLayout.leaves with
        | packed _ => rw [hlL, hlR] at hKindMatch; exact False.elim hKindMatch
        | nested ns2 =>
          unfold layoutTrees40With at htreesL htreesR
          rw [hlL] at htreesL; rw [hlR] at htreesR
          simp only [bind, Except.bind] at htreesL htreesR
          split at htreesL
          · cases htreesL
          · rename_i ts1 hm1
            split at htreesR
            · cases htreesR
            · rename_i ts2 hm2
              simp only [pure, Except.pure, Except.ok.injEq] at htreesL htreesR
              subst htreesL; subst htreesR
              obtain ⟨hLenN, hSlotMatch⟩ := hNestShape ns1 ns2 hlL hlR
              obtain ⟨hl1, hg1⟩ := mapM_slot_trees ns1 ts1 hm1
              obtain ⟨hl2, hg2⟩ := mapM_slot_trees ns2 ts2 hm2
              apply congrArg Leaves.nested
              apply List.ext_getElem hLenN
              intro i h1 h2
              rcases hSlotMatch i h1 h2 with ⟨hn1, hn2⟩ | ⟨child, a, c, ha, hc⟩
              · rw [hn1, hn2]
              · have ht1 := hg1 i h1 (by omega)
                have ht2 := hg2 i h2 (by omega)
                rw [ha] at ht1; rw [hc] at ht2
                have hp1 := merkleLayout8526_child_props sound lFits hlaidL hlL
                  (ha ▸ List.getElem_mem h1)
                have hp2 := merkleLayout8526_child_props sound rFits hlaidR hlR
                  (hc ▸ List.getElem_mem h2)
                obtain ⟨hrr, hnc, hcc1, hcc2⟩ :=
                  hTreePair i (by simpa [hl1] using h1) (by simpa [hl2] using h2)
                have haEq := ih (by omega) hp1.1 hp1.2.1 hp2.2.1 ht1 ht2 hcc1 hcc2 hnc hrr
                rw [ha, hc, haEq]
    have hLayoutEq : lLayout = rLayout := by
      cases lLayout; cases rLayout; simp_all
    subst hLayoutEq
    exact merkleLayout8526_injective sound lFits rFits hlaidL hlaidR

/--
**Constructive collision resistance of EIP-8526 SHAKE256/320 `hashTreeRoot8526`.**

Two admissible values with equal EIP-8526 roots are equal, or their traces yield a collision.

In the collision case, `findMessageCollision40` returns two distinct 80-byte `shake256_320` inputs.
-/
theorem hashTreeRoot8526_binding {shape : Desc} {left right : Value} {root : Bytes}
    (sound : shape.wellFormed = .ok ())
    (leftFits : Fits shape left) (rightFits : Fits shape right)
    (first : hashTreeRoot8526 shape left = .ok root)
    (second : hashTreeRoot8526 shape right = .ok root) :
    left = right ∨
      ∃ leftTree rightTree,
        valueTree40 shape left = .ok leftTree ∧
        valueTree40 shape right = .ok rightTree ∧
        ∃ a b,
          findMessageCollision40 (leftTree.messages shake256_320)
            (rightTree.messages shake256_320) =
            some (a, b) ∧
          a ∈ leftTree.messages shake256_320 ∧
          b ∈ rightTree.messages shake256_320 ∧
          a.size = 2 * bytesPerChunk40 ∧
          b.size = 2 * bytesPerChunk40 ∧
          a ≠ b ∧
          shake256_320 a = shake256_320 b := by
  obtain ⟨leftTree, hlTree, hlComp, hlRoot⟩ := valueTree40At_sound shape.nesting first
  obtain ⟨rightTree, hrTree, hrComp, hrRoot⟩ := valueTree40At_sound shape.nesting second
  cases hfind : findMessageCollision40 (leftTree.messages shake256_320)
      (rightTree.messages shake256_320) with
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨haMem, hbMem, haSz, hbSz, hne, hdig⟩ := findMessageCollision40_valid hfind
    exact .inr ⟨leftTree, rightTree, hlTree, hrTree, a, b, hfind,
      haMem, hbMem, haSz, hbSz, hne, hdig⟩
  | none =>
    have hnoCol : NoCollision40 leftTree rightTree := by
      intro ⟨a, haMem, b, hbMem, hne, hdig⟩
      have hnone := findMessageCollision40_eq_none_iff.mp hfind a haMem b hbMem
      exact hnone ⟨messages_size40 leftTree hlComp a haMem,
        messages_size40 rightTree hrComp b hbMem, hne, hdig⟩
    exact .inl (valueTree40At_eq_of_noCollision shape.nesting (Nat.le_refl _) sound leftFits
      rightFits hlTree hrTree hlComp hrComp hnoCol (hlRoot.trans hrRoot.symm))

end EthLib.Serialization.Ssz.Eip8526
