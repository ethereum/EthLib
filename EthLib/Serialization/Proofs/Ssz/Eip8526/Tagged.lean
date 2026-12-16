module

public import EthLib.Serialization.Ssz.Eip8526.Tagged

/-!
# Proofs: EIP-8526 hash-tagged declarations

Well-formedness enforces recursive hash homogeneity and rejects mixed-hash nesting.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

/-- Every composite child of a hash-homogeneous declaration shares its parent's hash. -/
theorem allHashesMatch_child {t child : TaggedDesc} {h k : HashKind}
    (matchAll : t.allHashesMatch h = true)
    (member : child ∈ t.children)
    (composite : child.hash? = some k) : h = k := by
  have hchild : child.allHashesMatch h = true := by
    cases t with
    | bool | uint _ | byteVector _ _ | byteList _ _
    | bitVector _ _ | bitList _ _ | progressiveBitList _ _ =>
      simp [TaggedDesc.children] at member
    | vector _ e _ | list _ e _ | progressiveList _ e _ =>
      simp [TaggedDesc.children] at member
      subst member
      simp only [TaggedDesc.allHashesMatch, Bool.and_eq_true] at matchAll
      exact matchAll.2
    | container _ _ fields | progressiveContainer _ _ _ fields =>
      simp only [TaggedDesc.children] at member
      simp only [TaggedDesc.allHashesMatch, Bool.and_eq_true, List.all_eq_true] at matchAll
      exact matchAll.2 ⟨child, member⟩ (List.mem_attach fields ⟨child, member⟩)
    | compatibleUnion _ _ opts =>
      simp only [TaggedDesc.children] at member
      simp only [TaggedDesc.allHashesMatch, Bool.and_eq_true, List.all_eq_true] at matchAll
      exact matchAll.2 ⟨child, member⟩ (List.mem_attach opts ⟨child, member⟩)
    | union _ opts =>
      simp only [TaggedDesc.children, List.mem_filterMap, id_eq] at member
      obtain ⟨opt, hopt, rfl⟩ := member
      simp only [TaggedDesc.allHashesMatch, Bool.and_eq_true, List.all_eq_true] at matchAll
      simpa using matchAll.2 ⟨some child, hopt⟩ (List.mem_attach opts ⟨some child, hopt⟩)
  cases child <;> simp [TaggedDesc.hash?] at composite <;> subst composite
  all_goals
    simp [TaggedDesc.allHashesMatch] at hchild
    first | exact hchild.symm | exact hchild.1.symm

/-- Every well-formed tagged declaration is hash-homogeneous. -/
theorem wellFormedWithHash_homogeneous {t : TaggedDesc}
    (valid : t.wellFormedWithHash = .ok ()) : t.homogeneous = true := by
  unfold TaggedDesc.wellFormedWithHash at valid
  cases h : t.homogeneous with
  | true => rfl
  | false =>
    simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at valid

/-- Every composite child of a well-formed composite shares its parent's declared hash. -/
theorem child_hash_eq {t child : TaggedDesc} {h k : HashKind}
    (valid : t.wellFormedWithHash = .ok ())
    (parent : t.hash? = some h)
    (member : child ∈ t.children)
    (composite : child.hash? = some k) : h = k := by
  have hom := wellFormedWithHash_homogeneous valid
  rw [TaggedDesc.homogeneous, parent] at hom
  exact allHashesMatch_child hom member composite

/-- Mixing hashes between a composite parent and any composite child is rejected. -/
theorem mixed_hash_rejected {t child : TaggedDesc} {h k : HashKind}
    (parent : t.hash? = some h)
    (member : child ∈ t.children)
    (composite : child.hash? = some k)
    (different : h ≠ k) : t.wellFormedWithHash ≠ .ok () := by
  intro valid
  exact different (child_hash_eq valid parent member composite)

/-- A well-formed composite resolves to its declared hash with or without matching override. -/
theorem resolveHash_composite {t : TaggedDesc} {h : HashKind}
    (valid : t.wellFormedWithHash = .ok ())
    (declared : t.hash? = some h) :
    t.resolveHash none = .ok h ∧ t.resolveHash (some h) = .ok h := by
  simp [TaggedDesc.resolveHash, valid, declared, bind, Except.bind, pure, Except.pure]

/-- Requesting a different hash than a composite's declared hash is rejected. -/
theorem resolveHash_mismatch {t : TaggedDesc} {h k : HashKind}
    (declared : t.hash? = some h) (different : h ≠ k) :
    t.resolveHash (some k) ≠ .ok k := by
  unfold TaggedDesc.resolveHash
  cases hv : t.wellFormedWithHash with
  | error e => simp [bind, Except.bind]
  | ok u =>
    have hbeq : (h == k) = false := beq_false_of_ne different
    simp [declared, hbeq, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A well-formed basic type defaults to SHA-256 and accepts any explicit hash override. -/
theorem resolveHash_basic {t : TaggedDesc} {h : HashKind}
    (valid : t.wellFormedWithHash = .ok ())
    (basic : t.hash? = none) :
    t.resolveHash none = .ok .sha256 ∧ t.resolveHash (some h) = .ok h := by
  simp [TaggedDesc.resolveHash, valid, basic, bind, Except.bind, pure, Except.pure]

/-- Uniformly tagging any `Desc` produces a declaration whose descendants all match `hash`. -/
theorem ofDesc_allHashesMatch (hash : HashKind) (d : Desc) :
    (TaggedDesc.ofDesc hash d).allHashesMatch hash = true := by
  match d with
  | .bool | .uint _ | .byteVector _ | .byteList _
  | .bitVector _ | .bitList _ | .progressiveBitList _ =>
    simp [TaggedDesc.ofDesc, TaggedDesc.allHashesMatch]
  | .vector e _ | .list e _ | .progressiveList e _ =>
    simp [TaggedDesc.ofDesc, TaggedDesc.allHashesMatch, ofDesc_allHashesMatch hash e]
  | .container _ fields | .progressiveContainer _ _ fields =>
    simp only [TaggedDesc.ofDesc, TaggedDesc.allHashesMatch, beq_self_eq_true, Bool.true_and,
      List.all_eq_true]
    intro ⟨f, hf⟩ _
    rw [List.mem_map] at hf
    obtain ⟨g, _, rfl⟩ := hf
    exact ofDesc_allHashesMatch hash g
  | .compatibleUnion _ opts =>
    simp only [TaggedDesc.ofDesc, TaggedDesc.allHashesMatch, beq_self_eq_true, Bool.true_and,
      List.all_eq_true]
    intro ⟨o, ho⟩ _
    rw [List.mem_map] at ho
    obtain ⟨g, _, rfl⟩ := ho
    exact ofDesc_allHashesMatch hash g

/-- Uniformly tagging any `Desc` produces a hash-homogeneous `TaggedDesc`. -/
theorem ofDesc_homogeneous (hk : HashKind) (d : Desc) :
    (TaggedDesc.ofDesc hk d).homogeneous = true := by
  unfold TaggedDesc.homogeneous
  cases h : (TaggedDesc.ofDesc hk d).hash? with
  | none => rfl
  | some k =>
    have hkeq : k = hk := by
      cases d <;> simp [TaggedDesc.ofDesc, TaggedDesc.hash?] at h <;> exact h.symm
    rw [hkeq]
    exact ofDesc_allHashesMatch hk d

/-- Erasing a uniformly tagged `Desc` recovers the original `Desc`. -/
theorem ofDesc_erase (hk : HashKind) : ∀ d : Desc, (TaggedDesc.ofDesc hk d).erase? = some d
  | .bool | .uint _ | .byteVector _ | .byteList _
  | .bitVector _ | .bitList _ | .progressiveBitList _ => by
    simp [TaggedDesc.ofDesc, TaggedDesc.erase?]
  | .vector e _ => by simp [TaggedDesc.ofDesc, TaggedDesc.erase?, ofDesc_erase hk e]
  | .list e _ => by simp [TaggedDesc.ofDesc, TaggedDesc.erase?, ofDesc_erase hk e]
  | .progressiveList e _ => by simp [TaggedDesc.ofDesc, TaggedDesc.erase?, ofDesc_erase hk e]
  | .container _ fields => by
    have hmap : ∀ fs : List Desc, (∀ g ∈ fs, (TaggedDesc.ofDesc hk g).erase? = some g) →
        (fs.map (TaggedDesc.ofDesc hk)).mapM TaggedDesc.erase? = some fs := by
      intro fs hfs
      induction fs with
      | nil => rfl
      | cons hd tl ih =>
        simp [List.mapM_cons, hfs hd List.mem_cons_self,
          ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))]
    simp [TaggedDesc.ofDesc, TaggedDesc.erase?,
      hmap fields (fun g _ => ofDesc_erase hk g)]
  | .progressiveContainer _ _ fields => by
    have hmap : ∀ fs : List Desc, (∀ g ∈ fs, (TaggedDesc.ofDesc hk g).erase? = some g) →
        (fs.map (TaggedDesc.ofDesc hk)).mapM TaggedDesc.erase? = some fs := by
      intro fs hfs
      induction fs with
      | nil => rfl
      | cons hd tl ih =>
        simp [List.mapM_cons, hfs hd List.mem_cons_self,
          ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))]
    simp [TaggedDesc.ofDesc, TaggedDesc.erase?,
      hmap fields (fun g _ => ofDesc_erase hk g)]
  | .compatibleUnion _ opts => by
    have hmap : ∀ fs : List Desc, (∀ g ∈ fs, (TaggedDesc.ofDesc hk g).erase? = some g) →
        (fs.map (TaggedDesc.ofDesc hk)).mapM TaggedDesc.erase? = some fs := by
      intro fs hfs
      induction fs with
      | nil => rfl
      | cons hd tl ih =>
        simp [List.mapM_cons, hfs hd List.mem_cons_self,
          ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))]
    simp [TaggedDesc.ofDesc, TaggedDesc.erase?,
      hmap opts (fun g _ => ofDesc_erase hk g)]

end EthLib.Serialization.Ssz.Eip8526
