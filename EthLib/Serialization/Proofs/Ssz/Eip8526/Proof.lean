module

public import EthLib.Serialization.Proofs.Ssz.Eip8526.Tree
public import EthLib.Serialization.Ssz.Eip8526.Proof

/-!
# Proofs: EIP-8526 40-byte Merkle proofs

Width enforcement, digest size, and constructive branch binding for 40-byte SHAKE256/320 proofs.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

open EthLib.Cryptography.Merkle

/-- Identity-monad `climb` with a polymorphic combiner, avoiding concrete hash unfolding. -/
private theorem climb_id_cons (f : Bytes → Bytes → Bytes) (p : Position)
    (current sibling : Bytes) (rest : List Bytes) :
    (climb (m := Id) (fun _ => f) p current (sibling :: rest)).run =
      (climb (m := Id) (fun _ => f) p.parent
        (f (ordered p current sibling).1 (ordered p current sibling).2) rest).run := rfl

/-- `climb` with `combineM shake256_320` on an empty branch returns the starting node. -/
@[simp] theorem climb40_nil (p : Position) (node : Bytes) :
    (climb (m := Id) (fun _ => combineM shake256_320) p node []).run = node := rfl

/-- `climb` with `combineM shake256_320` on a cons branch steps with `combine40`. -/
theorem climb40_cons (p : Position) (current sibling : Bytes) (rest : List Bytes) :
    (climb (m := Id) (fun _ => combineM shake256_320) p current (sibling :: rest)).run =
      (climb (m := Id) (fun _ => combineM shake256_320) p.parent
        (combine40 (ordered p current sibling).1 (ordered p current sibling).2) rest).run := by
  exact climb_id_cons (combineM (m := Id) shake256_320) p current sibling rest

/-- Climbing a 40-byte node along any branch produces a 40-byte digest. -/
theorem climb40_size (p : Position) (node : Bytes) (branch : List Bytes)
    (hnode : node.size = bytesPerChunk40) :
    ((climb (m := Id) (fun _ => combineM shake256_320) p node branch).run).size =
      bytesPerChunk40 := by
  induction branch generalizing p node with
  | nil => exact hnode
  | cons sibling rest ih =>
    rw [climb40_cons]
    exact ih p.parent _ (combine40_size _ _)

/-- `climbBranch40` on a 40-byte node yields a 40-byte digest. -/
theorem climbBranch40_size (index level : Nat) (node : Bytes) (branch : List Bytes)
    (hnode : node.size = bytesPerChunk40) :
    (climbBranch40 index level node branch).size = bytesPerChunk40 :=
  climb40_size ⟨level, index >>> level⟩ node branch hnode

/-- Any root returned by `calculateMerkleRoot40` is 40 bytes wide. -/
theorem calculateMerkleRoot40_size {leaf root : Bytes} {proof : List Bytes} {index : Nat}
    (h : calculateMerkleRoot40 leaf proof index = .ok root) :
    root.size = bytesPerChunk40 := by
  unfold calculateMerkleRoot40 at h
  simp only [bind, Except.bind] at h
  cases hl : checkChunk40 leaf with
  | error _ => rw [hl] at h; cases h
  | ok _ =>
    rw [hl] at h; dsimp only at h
    cases hp : checkChunks40 proof with
    | error _ => rw [hp] at h; cases h
    | ok _ =>
      rw [hp] at h; dsimp only at h
      have hleaf : leaf.size = bytesPerChunk40 := checkChunk40_ok_iff.mp hl
      unfold calculateMerkleRootUnchecked40 at h
      simp only [bind, Except.bind] at h
      cases hlen : gindexDepth40 index with
      | error _ => rw [hlen] at h; cases h
      | ok depth =>
        rw [hlen] at h; dsimp only at h
        split at h
        · cases h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact climbBranch40_size index 0 leaf proof hleaf

/-- `verifyMerkleProof40` rejects any expected root whose byte width is not 40. -/
theorem verifyMerkleProof40_rejects_bad_root {leaf root : Bytes} {proof : List Bytes}
    {index : Nat} (hbad : root.size ≠ bytesPerChunk40) :
    ∃ err, verifyMerkleProof40 leaf proof index root = .error err := by
  unfold verifyMerkleProof40
  simp only [bind, Except.bind]
  cases hr : checkChunk40 root with
  | error e => exact ⟨e, rfl⟩
  | ok _ => exact absurd (checkChunk40_ok_iff.mp hr) hbad

/-- `verifyMerkleProof40` rejects any leaf whose byte width is not 40. -/
theorem verifyMerkleProof40_rejects_bad_leaf {leaf root : Bytes} {proof : List Bytes}
    {index : Nat} (hbad : leaf.size ≠ bytesPerChunk40) :
    ∃ err, verifyMerkleProof40 leaf proof index root = .error err := by
  unfold verifyMerkleProof40 calculateMerkleRoot40
  simp only [bind, Except.bind]
  cases hr : checkChunk40 root with
  | error e => exact ⟨e, rfl⟩
  | ok _ =>
    cases hl : checkChunk40 leaf with
    | error e => exact ⟨e, rfl⟩
    | ok _ => exact absurd (checkChunk40_ok_iff.mp hl) hbad

/-- `verifyMerkleProof40` rejects any branch containing a node whose byte width is not 40. -/
theorem verifyMerkleProof40_rejects_bad_branch {leaf root node : Bytes} {proof : List Bytes}
    {index : Nat} (hmem : node ∈ proof) (hbad : node.size ≠ bytesPerChunk40) :
    ∃ err, verifyMerkleProof40 leaf proof index root = .error err := by
  unfold verifyMerkleProof40 calculateMerkleRoot40
  simp only [bind, Except.bind]
  cases hr : checkChunk40 root with
  | error e => exact ⟨e, rfl⟩
  | ok _ =>
    cases hl : checkChunk40 leaf with
    | error e => exact ⟨e, rfl⟩
    | ok _ =>
      cases hp : checkChunks40 proof with
      | error e => exact ⟨e, rfl⟩
      | ok _ => exact absurd (checkChunks40_ok_iff.mp hp node hmem) hbad

/-- `verifyMerkleMultiproof40` rejects any expected root whose byte width is not 40. -/
theorem verifyMerkleMultiproof40_rejects_bad_root {leaves proof : List Bytes} {root : Bytes}
    {indices : List Nat} (hbad : root.size ≠ bytesPerChunk40) :
    ∃ err, verifyMerkleMultiproof40 leaves proof indices root = .error err := by
  unfold verifyMerkleMultiproof40
  simp only [bind, Except.bind]
  cases hr : checkChunk40 root with
  | error e => exact ⟨e, rfl⟩
  | ok _ => exact absurd (checkChunk40_ok_iff.mp hr) hbad

/-- `verifyMerkleMultiproof40` rejects any non-40-byte leaf. -/
theorem verifyMerkleMultiproof40_rejects_bad_leaf {leaves proof : List Bytes} {leaf root : Bytes}
    {indices : List Nat} (hmem : leaf ∈ leaves) (hbad : leaf.size ≠ bytesPerChunk40) :
    ∃ err, verifyMerkleMultiproof40 leaves proof indices root = .error err := by
  unfold verifyMerkleMultiproof40 calculateMultiMerkleRoot40
  simp only [bind, Except.bind]
  cases hr : checkChunk40 root with
  | error e => exact ⟨e, rfl⟩
  | ok _ =>
    cases hl : checkChunks40 leaves with
    | error e => exact ⟨e, rfl⟩
    | ok _ => exact absurd (checkChunks40_ok_iff.mp hl leaf hmem) hbad

/-- `verifyMerkleMultiproof40` rejects any non-40-byte helper node. -/
theorem verifyMerkleMultiproof40_rejects_bad_proof {leaves proof : List Bytes} {node root : Bytes}
    {indices : List Nat} (hmem : node ∈ proof) (hbad : node.size ≠ bytesPerChunk40) :
    ∃ err, verifyMerkleMultiproof40 leaves proof indices root = .error err := by
  unfold verifyMerkleMultiproof40 calculateMultiMerkleRoot40
  simp only [bind, Except.bind]
  cases hr : checkChunk40 root with
  | error e => exact ⟨e, rfl⟩
  | ok _ =>
    cases hl : checkChunks40 leaves with
    | error e => exact ⟨e, rfl⟩
    | ok _ =>
      cases hp : checkChunks40 proof with
      | error e => exact ⟨e, rfl⟩
      | ok _ => exact absurd (checkChunks40_ok_iff.mp hp node hmem) hbad

/-- Build the 40-byte `CommitmentTree` traced by climbing a single branch. -/
def climbTree40 : Position → CommitmentTree → List Bytes → CommitmentTree
  | _, current, [] => current
  | p, current, sibling :: rest =>
    let pair := ordered p current (.leaf sibling)
    climbTree40 p.parent (.fork pair.1 pair.2) rest

/-- `climbTree40` preserves `Complete40`. -/
theorem climbTree40_complete (p : Position) (current : CommitmentTree) (branch : List Bytes)
    (hcur : Complete40 current) (hbr : ∀ s ∈ branch, s.size = bytesPerChunk40) :
    Complete40 (climbTree40 p current branch) := by
  induction branch generalizing p current with
  | nil => exact hcur
  | cons s rest ih =>
    apply ih
    · unfold ordered
      split
      · exact ⟨hcur, hbr s List.mem_cons_self⟩
      · exact ⟨hbr s List.mem_cons_self, hcur⟩
    · intro x hx
      exact hbr x (List.mem_cons_of_mem _ hx)

/-- `climbTree40` preserves `CommitmentTree.SameShape` for equal-length branches. -/
theorem climbTree40_sameShape (p : Position) (a b : CommitmentTree) (xs ys : List Bytes)
    (hshape : CommitmentTree.SameShape a b) (hlen : xs.length = ys.length) :
    CommitmentTree.SameShape (climbTree40 p a xs) (climbTree40 p b ys) := by
  induction xs generalizing p a b ys with
  | nil =>
    cases ys with
    | nil => exact hshape
    | cons _ _ => simp at hlen
  | cons x rx ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ry =>
      apply ih
      · unfold ordered
        split
        · exact ⟨hshape, trivial⟩
        · exact ⟨trivial, hshape⟩
      · simpa using hlen

/-- The root of `climbTree40` equals `climb` with `combineM shake256_320`. -/
theorem climbTree40_root (p : Position) (current : CommitmentTree) (branch : List Bytes) :
    (climbTree40 p current branch).root shake256_320 =
      (climb (m := Id) (fun _ => combineM shake256_320) p
        (current.root shake256_320) branch).run := by
  induction branch generalizing p current with
  | nil => rfl
  | cons s rest ih =>
    rw [climbTree40, climb40_cons, ih]
    have hstep :
        (CommitmentTree.fork (ordered p current (.leaf s)).1
          (ordered p current (.leaf s)).2).root shake256_320 =
        combine40 (ordered p (current.root shake256_320) s).1
          (ordered p (current.root shake256_320) s).2 := by
      unfold ordered
      split <;> exact root_fork_shake256_320 _ _
    exact congrArg
      (fun x => (climb (m := Id) (fun _ => combineM shake256_320) p.parent x rest).run) hstep

/-- Equal `climbTree40` trees with equal branch lengths imply equal starting trees and branches. -/
theorem climbTree40_inj (p : Position) (a b : CommitmentTree) (xs ys : List Bytes)
    (hshape : CommitmentTree.SameShape a b) (hlen : xs.length = ys.length)
    (heq : climbTree40 p a xs = climbTree40 p b ys) :
    a = b ∧ xs = ys := by
  induction xs generalizing p a b ys with
  | nil =>
    cases ys with
    | nil => exact ⟨heq, rfl⟩
    | cons _ _ => simp at hlen
  | cons x rx ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ry =>
      have hsub : CommitmentTree.SameShape
          (.fork (ordered p a (.leaf x)).1 (ordered p a (.leaf x)).2)
          (.fork (ordered p b (.leaf y)).1 (ordered p b (.leaf y)).2) := by
        unfold ordered
        split
        · exact ⟨hshape, trivial⟩
        · exact ⟨trivial, hshape⟩
      obtain ⟨hfork, hrest⟩ := ih p.parent _ _ ry hsub (by simpa using hlen) heq
      unfold ordered at hfork
      split at hfork
      · cases hfork
        exact ⟨rfl, congrArg (x :: ·) hrest⟩
      · cases hfork
        exact ⟨rfl, congrArg (x :: ·) hrest⟩

/-- Two distinct verified 40-byte proofs for one index and root yield an 80-byte collision. -/
theorem verifyMerkleProof40_binding {leaf₁ leaf₂ root : Bytes} {proof₁ proof₂ : List Bytes}
    {index : Nat}
    (h1 : verifyMerkleProof40 leaf₁ proof₁ index root = .ok true)
    (h2 : verifyMerkleProof40 leaf₂ proof₂ index root = .ok true)
    (hdiff : leaf₁ ≠ leaf₂ ∨ proof₁ ≠ proof₂) :
    ∃ a b,
      findMessageCollision40
        ((climbTree40 ⟨0, index >>> 0⟩ (.leaf leaf₁) proof₁).messages shake256_320)
        ((climbTree40 ⟨0, index >>> 0⟩ (.leaf leaf₂) proof₂).messages shake256_320) =
        some (a, b) ∧
      MessageCollision40 a b := by
  have unpack : ∀ {leaf : Bytes} {proof : List Bytes},
      verifyMerkleProof40 leaf proof index root = .ok true →
      leaf.size = bytesPerChunk40 ∧
      (∀ s ∈ proof, s.size = bytesPerChunk40) ∧
      (∃ depth, gindexDepth40 index = .ok depth ∧ proof.length = depth) ∧
      climbBranch40 index 0 leaf proof = root := by
    intro leaf proof hv
    unfold verifyMerkleProof40 calculateMerkleRoot40 at hv
    simp only [bind, Except.bind] at hv
    cases hr : checkChunk40 root with
    | error _ => rw [hr] at hv; cases hv
    | ok _ =>
      rw [hr] at hv; dsimp only at hv
      cases hl : checkChunk40 leaf with
      | error _ => rw [hl] at hv; cases hv
      | ok _ =>
        rw [hl] at hv; dsimp only at hv
        cases hp : checkChunks40 proof with
        | error _ => rw [hp] at hv; cases hv
        | ok _ =>
          rw [hp] at hv; dsimp only at hv
          cases hcalc : calculateMerkleRootUnchecked40 leaf proof index with
          | error _ => rw [hcalc] at hv; cases hv
          | ok rebuilt =>
            rw [hcalc] at hv; dsimp only at hv
            simp only [pure, Except.pure, Except.ok.injEq, beq_iff_eq] at hv
            subst hv
            unfold calculateMerkleRootUnchecked40 at hcalc
            simp only [bind, Except.bind] at hcalc
            cases hlen : gindexDepth40 index with
            | error _ => rw [hlen] at hcalc; cases hcalc
            | ok depth =>
              rw [hlen] at hcalc; dsimp only at hcalc
              split at hcalc
              · cases hcalc
              · rename_i hne
                simp only [pure, Except.pure, Except.ok.injEq] at hcalc
                have hpl : proof.length = depth := by
                  simpa [bne_iff_ne] using hne
                exact ⟨checkChunk40_ok_iff.mp hl, checkChunks40_ok_iff.mp hp,
                  ⟨depth, rfl, hpl⟩, hcalc⟩
  obtain ⟨hl1, hp1, ⟨d1, hd1, hlen1⟩, hr1⟩ := unpack h1
  obtain ⟨hl2, hp2, ⟨d2, hd2, hlen2⟩, hr2⟩ := unpack h2
  have hdEq : d1 = d2 := by
    have := hd1.symm.trans hd2
    cases this
    rfl
  have hlenEq : proof₁.length = proof₂.length := hlen1.trans (hdEq.trans hlen2.symm)
  let t1 := climbTree40 ⟨0, index >>> 0⟩ (.leaf leaf₁) proof₁
  let t2 := climbTree40 ⟨0, index >>> 0⟩ (.leaf leaf₂) proof₂
  have hc1 : Complete40 t1 := climbTree40_complete _ _ _ hl1 hp1
  have hc2 : Complete40 t2 := climbTree40_complete _ _ _ hl2 hp2
  have hsh : CommitmentTree.SameShape t1 t2 := climbTree40_sameShape _ _ _ _ _ trivial hlenEq
  have hrootEq : t1.root shake256_320 = t2.root shake256_320 := by
    change (climbTree40 ⟨0, index >>> 0⟩ (.leaf leaf₁) proof₁).root shake256_320 =
      (climbTree40 ⟨0, index >>> 0⟩ (.leaf leaf₂) proof₂).root shake256_320
    rw [climbTree40_root, climbTree40_root]
    exact hr1.trans hr2.symm
  rcases binding40 t1 t2 hc1 hc2 hsh hrootEq with htEq | col
  · obtain ⟨hleafEq, hproofEq⟩ :=
      climbTree40_inj ⟨0, index >>> 0⟩ (.leaf leaf₁) (.leaf leaf₂) proof₁ proof₂ trivial hlenEq htEq
    cases hleafEq
    rcases hdiff with hne | hne
    · exact absurd rfl hne
    · exact absurd hproofEq hne
  · obtain ⟨a, ha, b, hb, hne, hsame⟩ := col
    have hmc : MessageCollision40 a b :=
      ⟨messages_size40 t1 hc1 a ha, messages_size40 t2 hc2 b hb, hne, hsame⟩
    cases hfound : findMessageCollision40 (t1.messages shake256_320) (t2.messages shake256_320) with
    | none =>
      exact absurd hmc ((findMessageCollision40_eq_none_iff).mp hfound a ha b hb)
    | some pair =>
      obtain ⟨pa, pb⟩ := pair
      have ⟨_, _, hcol⟩ := findMessageCollision40_valid hfound
      exact ⟨pa, pb, rfl, hcol⟩

end EthLib.Serialization.Ssz.Eip8526
