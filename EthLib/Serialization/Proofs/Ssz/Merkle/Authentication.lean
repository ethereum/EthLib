module

public import EthLib.Serialization.Proofs.Ssz.Merkle.Verify
public import EthLib.Cryptography.Proofs.Hash.Sha256
public import EthLib.Cryptography.Proofs.Merkle.Binding.Collision

/-! Conflicting branch openings expose a SHA-256 collision between two 64-byte messages.

The collision sits at the lowest node where the two branches meet.

Each of the two messages is one its own branch hashes, not an arbitrary hash input.

The climb and the search also take another node hash, such as the answer table of an oracle.

It also gives when a root rebuilt from one branch succeeds, answers false or fails, and why. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Every parent digest is a complete SSZ node, regardless of the child inputs. -/
@[simp] theorem combine_size (left right : Bytes) : (combine left right).size = bytesPerChunk := by
  -- SHA-256 produces thirty-two bytes independently of the message contents.
  exact Cryptography.Hash.Sha256.hash_size (left ++ right)

/-- The climb with SHA-256 in the identity monad is the climb of the specification. -/
@[simp] theorem climbBranchM_sha256 (index level : Nat) (node : Bytes) (branch : List Bytes) :
    (climbBranchM (m := Id) Cryptography.Hash.Sha256.hash index level node branch).run =
      climbBranch index level node branch :=
  rfl

/-- The messages a branch hashes, from its starting node up: each pair of nodes, concatenated.

The hash is SHA-256 unless another one is given. -/
def branchMessages (index level : Nat) (node : Bytes) (proof : List Bytes)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) : List Bytes :=
  (Cryptography.Merkle.climbPairs (fun _ => combineM (m := Id) hash)
      { level, index := index >>> level } node proof).map fun x => x.1 ++ x.2

/-- One step of the messages: the two nodes in the order the index bit gives, then the parent's. -/
theorem branchMessages_cons (index level : Nat) (node sibling : Bytes) (rest : List Bytes) :
    branchMessages index level node (sibling :: rest)
      = (if gindexBit index level then sibling ++ node else node ++ sibling) ::
          branchMessages index (level + 1)
            (if gindexBit index level then combine sibling node else combine node sibling)
            rest := by
  -- An even shifted index is a clear bit, which keeps the node on the left.
  unfold branchMessages
  simp only [Cryptography.Merkle.climbPairs, Cryptography.Merkle.Position.parent_mk,
    List.map_cons, ← Nat.shiftRight_succ]
  rcases Nat.mod_two_eq_zero_or_one (index >>> level) with h | h <;>
    simp [Cryptography.Merkle.ordered_eq_ite, gindexBit_parity, h] <;> rfl

/-- The collision two branches from one index run into, if any.

It is the two messages of the lowest node where the branches hash different pairs to one parent.

The hash is SHA-256 unless another one is given. -/
def findBranchCollision (index level : Nat) (left right : Bytes)
    (leftProof rightProof : List Bytes)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) : Option (Bytes × Bytes) :=
  (Cryptography.Merkle.findCollision (m := Id) (fun _ => combineM (m := Id) hash)
      { level, index := index >>> level } left right leftProof rightProof).run.map
    fun c => (c.x.1 ++ c.x.2, c.y.1 ++ c.y.2)

/-- One branch compared with itself gives no collision, so the search can fail. -/
theorem findBranchCollision_self (index level : Nat) (node : Bytes) (proof : List Bytes) :
    findBranchCollision index level node node proof proof = none := by
  unfold findBranchCollision
  rw [Cryptography.Merkle.findCollision_self]
  rfl

/-- Between branches of complete nodes, the search returns two different 64-byte messages. -/
theorem findBranchCollision_valid_of_width
    -- `hash` is the node hash.
    (hash : ByteArray → ByteArray)
    -- Every digest of the hash has 32 bytes.
    (width : ∀ x, (hash x).size = 32)
    -- Fix the index, the starting level, the two starting nodes, their branches and two messages.
    {index level : Nat} {left right : Bytes}
    {leftProof rightProof : List Bytes} {a b : Bytes}
    -- The left starting node is one 32-byte chunk.
    (leftWidth : left.size = bytesPerChunk)
    -- The right starting node is one 32-byte chunk.
    (rightWidth : right.size = bytesPerChunk)
    -- Every node of the left branch is one 32-byte chunk.
    (leftWidths : ∀ node ∈ leftProof, node.size = bytesPerChunk)
    -- Every node of the right branch is one 32-byte chunk.
    (rightWidths : ∀ node ∈ rightProof, node.size = bytesPerChunk)
    -- The search over the two branches returns the messages `a` and `b`.
    (found : findBranchCollision index level left right leftProof rightProof hash = some (a, b)) :
    -- The message `a` has 64 bytes.
    a.size = 2 * bytesPerChunk ∧
      -- The message `b` has 64 bytes.
      b.size = 2 * bytesPerChunk ∧
      -- The two messages differ.
      a ≠ b ∧
      -- The two messages have one digest.
      hash a = hash b := by
  -- The two messages are those of a node collision.
  obtain ⟨c, hc, pair⟩ := Option.map_eq_some_iff.mp found
  cases pair
  obtain ⟨⟨different, joined⟩, -⟩ := Cryptography.Merkle.findCollision_valid _ _ _ _ _ _ c hc
  -- Every node the two climbs hash has 32 bytes, since a parent is a digest of the hash.
  obtain ⟨x1, x2, y1, y2⟩ := Cryptography.Merkle.findCollision_children _
    (fun node => node.size = bytesPerChunk) (fun _ x y => width (x ++ y))
    leftWidth rightWidth leftWidths rightWidths hc
  refine ⟨by simp [x1, x2, Nat.two_mul], by simp [y1, y2, Nat.two_mul],
    fun equal => different ?_, ?_⟩
  · -- Fixed child widths keep the boundary between the two children in place.
    have joinedData := congrArg ByteArray.data equal
    rw [ByteArray.data_append, ByteArray.data_append] at joinedData
    obtain ⟨h1, h2⟩ := Array.append_inj joinedData (x1.trans y1.symm)
    exact Prod.ext (ByteArray.ext h1) (ByteArray.ext h2)
  · -- The two pairs hash to one parent, which is the digest of their messages.
    exact joined

/-- Between branches of complete nodes, the search returns two different 64-byte messages. -/
theorem findBranchCollision_valid
    -- Fix the index, the starting level, the two starting nodes, their branches and two messages.
    {index level : Nat} {left right : Bytes}
    {leftProof rightProof : List Bytes} {a b : Bytes}
    -- The left starting node is one 32-byte chunk.
    (leftWidth : left.size = bytesPerChunk)
    -- The right starting node is one 32-byte chunk.
    (rightWidth : right.size = bytesPerChunk)
    -- Every node of the left branch is one 32-byte chunk.
    (leftWidths : ∀ node ∈ leftProof, node.size = bytesPerChunk)
    -- Every node of the right branch is one 32-byte chunk.
    (rightWidths : ∀ node ∈ rightProof, node.size = bytesPerChunk)
    -- The search with SHA-256 over the two branches returns the messages `a` and `b`.
    (found : findBranchCollision index level left right leftProof rightProof = some (a, b)) :
    -- The message `a` has 64 bytes.
    a.size = 2 * bytesPerChunk ∧
      -- The message `b` has 64 bytes.
      b.size = 2 * bytesPerChunk ∧
      -- The two messages differ.
      a ≠ b ∧
      -- The two messages have one SHA-256 digest.
      Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b :=
  findBranchCollision_valid_of_width _ Cryptography.Hash.Sha256.hash_size leftWidth rightWidth
    leftWidths rightWidths found

/-- Each message the search returns is one its own branch hashes. -/
theorem findBranchCollision_mem {hash : ByteArray → ByteArray} {index level : Nat}
    {left right : Bytes} {leftProof rightProof : List Bytes} {a b : Bytes}
    (found : findBranchCollision index level left right leftProof rightProof hash = some (a, b)) :
    a ∈ branchMessages index level left leftProof hash ∧
      b ∈ branchMessages index level right rightProof hash := by
  -- The two messages are those of a node collision, whose pairs the two climbs hash.
  obtain ⟨c, hc, pair⟩ := Option.map_eq_some_iff.mp found
  cases pair
  obtain ⟨hx, hy⟩ := Cryptography.Merkle.findCollision_mem_climbPairs _ hc
  exact ⟨List.mem_map_of_mem hx, List.mem_map_of_mem hy⟩

/-- Two same-length branches from one index with the same root start from one node.

Otherwise the search returns a pair of messages, for any node hash.

They form a collision when every digest has 32 bytes. -/
theorem climbBranchM_binding (hash : ByteArray → ByteArray) {index level : Nat}
    {left right : Bytes} {leftProof rightProof : List Bytes}
    (lengths : leftProof.length = rightProof.length)
    (same : (climbBranchM (m := Id) hash index level left leftProof).run =
      (climbBranchM (m := Id) hash index level right rightProof).run) :
    left = right ∨
      (findBranchCollision index level left right leftProof rightProof hash).isSome := by
  rcases Cryptography.Merkle.climb_binding _ _ _ ⟨level, index >>> level⟩ left right lengths same
    with ⟨leaves, -⟩ | found
  · exact .inl leaves
  · exact .inr (by simpa [findBranchCollision, Id.run] using found)

/-- Two same-length branches from one index with the same root start from one node.

Otherwise the search finds a collision. -/
theorem climbBranch_binding {index level : Nat} {left right : Bytes}
    {leftProof rightProof : List Bytes}
    (lengths : leftProof.length = rightProof.length)
    (same : climbBranch index level left leftProof = climbBranch index level right rightProof) :
    left = right ∨ (findBranchCollision index level left right leftProof rightProof).isSome :=
  climbBranchM_binding Cryptography.Hash.Sha256.hash lengths same

/-- A branch passes width validation exactly when every supplied sibling is a full node. -/
theorem checkChunks_ok_iff (nodes : List Bytes) :
    checkChunks nodes = .ok () ↔ ∀ node ∈ nodes, node.size = bytesPerChunk := by
  -- Validation visits every sibling and succeeds precisely when each has width 32.
  induction nodes with
  | nil => simp [checkChunks]
  | cons node nodes ih =>
    by_cases width : node.size = bytesPerChunk <;>
      simp [checkChunks, checkChunk_eq, width, Bind.bind, Except.bind, ih]

/-- Checking two node lists in turn is checking the two joined. -/
theorem checkChunks_append (first second : List Bytes) :
    checkChunks (first ++ second) = (do checkChunks first; checkChunks second) := by
  induction first with
  | nil => simp [checkChunks, bind, Except.bind]
  | cons head rest ih =>
    simp only [List.cons_append, checkChunks, ih]
    cases checkChunk head <;> simp [bind, Except.bind]

/-- The width check fails exactly with the width of the first node that is not 32 bytes. -/
theorem checkChunks_eq_error_iff (nodes : List Bytes) (fault : Err) :
    checkChunks nodes = .error fault ↔
      ∃ node, nodes.find? (fun n => n.size != bytesPerChunk) = some node ∧
        .count bytesPerChunk node.size = fault := by
  induction nodes with
  | nil => simp [checkChunks]
  | cons head rest ih =>
    by_cases good : head.size = bytesPerChunk <;>
      simp_all [checkChunks, checkChunk_eq, bind, Except.bind]

/-- Root calculation succeeds exactly when the width checks and the unchecked rebuild pass. -/
theorem calculateMerkleRoot_eq_ok_iff_unchecked {leaf rebuilt : Bytes} {proof : List Bytes}
    {index : Nat} :
    calculateMerkleRoot leaf proof index = .ok rebuilt ↔
      leaf.size = bytesPerChunk ∧ (∀ node ∈ proof, node.size = bytesPerChunk) ∧
        calculateMerkleRootUnchecked leaf proof index = .ok rebuilt := by
  -- The width checks either report an error or return the root from the unchecked rebuild.
  simp only [calculateMerkleRoot, ← checkChunks_ok_iff]
  cases checkChunks proof <;> cases calculateMerkleRootUnchecked leaf proof index <;>
    by_cases leafWidth : leaf.size = bytesPerChunk <;>
    simp_all [checkChunk_eq, Bind.bind, Except.bind, pure, Except.pure]

/-- Acceptance requires complete nodes and reconstruction of exactly the expected root. -/
theorem verifyMerkleProof_eq_true_iff (leaf : Bytes) (proof : List Bytes) (index : Nat) (root : Bytes) :
    verifyMerkleProof leaf proof index root = .ok true ↔
      leaf.size = bytesPerChunk ∧
      (∀ node ∈ proof, node.size = bytesPerChunk) ∧ calculateMerkleRootUnchecked leaf proof index = .ok root := by
  -- A successful answer is a root calculation that returns the expected root.
  rw [← calculateMerkleRoot_eq_ok_iff_unchecked]
  unfold verifyMerkleProof
  cases calculateMerkleRoot leaf proof index <;> simp [Bind.bind, Except.bind, pure, Except.pure]

/-- A branch that rebuilds a root has the depth of its index, and climbs to that root. -/
theorem calculateMerkleRootUnchecked_shape {leaf root : Bytes} {proof : List Bytes} {index : Nat}
    (built : calculateMerkleRootUnchecked leaf proof index = .ok root) :
    proof.length = Nat.log2 index ∧ climbBranch index 0 leaf proof = root := by
  -- The validated index fixes the branch length before reconstruction can return a root.
  unfold calculateMerkleRootUnchecked at built
  cases measured : gindexLength index with
  | error fault => simp [measured, Bind.bind, Except.bind] at built
  | ok depth =>
    have depthIs := (gindexLength_ok measured).1
    simp only [measured, Bind.bind, Except.bind] at built
    split at built
    · simp at built
    · simp only [pure, Except.pure, Except.ok.injEq] at built
      exact ⟨by simp_all, built⟩

/-- Conflicting accepted openings at one index expose a collision of two 64-byte messages. -/
theorem verifyMerkleProof_binding
    -- Fix the two leaves, the root, the two branches and the generalized index.
    {left right root : Bytes} {leftProof rightProof : List Bytes}
    {index : Nat}
    -- The left leaf and its branch are accepted against `root` at `index`.
    (first : verifyMerkleProof left leftProof index root = .ok true)
    -- The right leaf and its branch are accepted against `root` at `index`.
    (second : verifyMerkleProof right rightProof index root = .ok true) :
    -- Either the two leaves are equal.
    left = right ∨
      -- Or the search from the leaves returns two messages `a` and `b`.
      ∃ a b, findBranchCollision index 0 left right leftProof rightProof = some (a, b) ∧
        -- The message `a` is one the left branch hashes.
        a ∈ branchMessages index 0 left leftProof ∧
        -- The message `b` is one the right branch hashes.
        b ∈ branchMessages index 0 right rightProof ∧
        -- The two messages have 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- The two messages differ.
        a ≠ b ∧
        -- The two messages have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b := by
  -- Acceptance supplies the widths and common branch depth required by collision extraction.
  obtain ⟨leftWidth, leftWidths, leftBuilt⟩ := (verifyMerkleProof_eq_true_iff ..).mp first
  obtain ⟨rightWidth, rightWidths, rightBuilt⟩ := (verifyMerkleProof_eq_true_iff ..).mp second
  -- A shared generalized index gives equal branch depths even when sibling bytes differ.
  obtain ⟨leftLength, leftRoot⟩ := calculateMerkleRootUnchecked_shape leftBuilt
  obtain ⟨rightLength, rightRoot⟩ := calculateMerkleRootUnchecked_shape rightBuilt
  -- Compare the two upward computations, with no injectivity or collision-resistance axiom.
  rcases climbBranch_binding (leftLength.trans rightLength.symm)
      (leftRoot.trans rightRoot.symm) with
    leaves | found
  · exact .inl leaves
  · -- The search names the two messages: each is hashed along its own branch, and they collide.
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨aIn, bIn⟩ := findBranchCollision_mem hab
    exact .inr ⟨a, b, hab, aIn, bIn,
      findBranchCollision_valid leftWidth rightWidth leftWidths rightWidths hab⟩

/-- A branch over an index that names no node, or names the root, rebuilds nothing. -/
private theorem calculateMerkleRootUnchecked_two {leaf root : Bytes} {proof : List Bytes}
    {index : Nat} (built : calculateMerkleRootUnchecked leaf proof index = .ok root) :
    2 ≤ index := by
  -- The length check refuses the zero index and the root before any climb.
  unfold calculateMerkleRootUnchecked at built
  cases measured : gindexLength index with
  | error fault => simp [measured, Bind.bind, Except.bind] at built
  | ok depth =>
    obtain ⟨depthIs, named, nonzero⟩ := gindexLength_ok measured
    have upper := (gindexDepth_bounds named).2
    rcases Nat.lt_or_ge index 2 with small | two
    · have one : index = 1 := by omega
      subst one
      simp at depthIs
      omega
    · exact two

/--
The unchecked rebuild succeeds exactly at an index below the root, with one node per level.

Its result is then the climb from the leaf.
-/
theorem calculateMerkleRootUnchecked_eq_ok_iff {leaf rebuilt : Bytes}
    {proof : List Bytes} {index : Nat} :
    calculateMerkleRootUnchecked leaf proof index = .ok rebuilt ↔
      2 ≤ index ∧ proof.length = Nat.log2 index ∧ climbBranch index 0 leaf proof = rebuilt := by
  constructor
  · intro built
    exact ⟨calculateMerkleRootUnchecked_two built, calculateMerkleRootUnchecked_shape built⟩
  · rintro ⟨two, length, rfl⟩
    -- An index of at least two has a nonzero depth, which the branch length matches.
    simp [calculateMerkleRootUnchecked, gindexLength_of_two two, length, Bind.bind, Except.bind,
      pure, Except.pure]

/--
Root calculation succeeds exactly at an index below the root, with one branch node per level.

The leaf and every branch node must also be 32 bytes wide.

Its result is then the climb from the leaf.
-/
theorem calculateMerkleRoot_eq_ok_iff {leaf rebuilt : Bytes} {proof : List Bytes}
    {index : Nat} :
    calculateMerkleRoot leaf proof index = .ok rebuilt ↔
      2 ≤ index ∧ proof.length = Nat.log2 index ∧ leaf.size = bytesPerChunk ∧
      (∀ node ∈ proof, node.size = bytesPerChunk) ∧ climbBranch index 0 leaf proof = rebuilt := by
  rw [calculateMerkleRoot_eq_ok_iff_unchecked, calculateMerkleRootUnchecked_eq_ok_iff]
  constructor
  · rintro ⟨leafWidth, widths, two, length, climbed⟩
    exact ⟨two, length, leafWidth, widths, climbed⟩
  · rintro ⟨two, length, leafWidth, widths, climbed⟩
    exact ⟨leafWidth, widths, two, length, climbed⟩

/--
Verification returns false exactly at an index below the root, with one branch node per level.

The leaf and every branch node must also be 32 bytes wide, and the climb must miss the root.
-/
theorem verifyMerkleProof_eq_false_iff {leaf root : Bytes} {proof : List Bytes} {index : Nat} :
    verifyMerkleProof leaf proof index root = .ok false ↔
      2 ≤ index ∧ proof.length = Nat.log2 index ∧ leaf.size = bytesPerChunk ∧
      (∀ node ∈ proof, node.size = bytesPerChunk) ∧ climbBranch index 0 leaf proof ≠ root := by
  constructor
  · intro verified
    cases built : calculateMerkleRoot leaf proof index with
    | error fault =>
      simp [verifyMerkleProof, built, Bind.bind, Except.bind] at verified
    | ok rebuilt =>
      have different : rebuilt ≠ root := by
        simpa [verifyMerkleProof, built, Bind.bind, Except.bind, pure, Except.pure,
          beq_eq_false_iff_ne] using verified
      obtain ⟨two, length, leafWidth, widths, climbed⟩ := calculateMerkleRoot_eq_ok_iff.mp built
      exact ⟨two, length, leafWidth, widths, fun same => different (climbed.symm.trans same)⟩
  · rintro ⟨two, length, leafWidth, widths, different⟩
    have built : calculateMerkleRoot leaf proof index = .ok (climbBranch index 0 leaf proof) :=
      calculateMerkleRoot_eq_ok_iff.mpr ⟨two, length, leafWidth, widths, rfl⟩
    simp [verifyMerkleProof, built, Bind.bind, Except.bind, pure, Except.pure,
      beq_eq_false_iff_ne, different]

/-- Verification fails exactly with the error of root calculation. -/
theorem verifyMerkleProof_eq_error_iff {leaf root : Bytes} {proof : List Bytes} {index : Nat}
    {fault : Err} :
    verifyMerkleProof leaf proof index root = .error fault ↔
      calculateMerkleRoot leaf proof index = .error fault := by
  unfold verifyMerkleProof
  cases calculateMerkleRoot leaf proof index <;>
    simp [Bind.bind, Except.bind, pure, Except.pure]

/-- Index zero is refused as naming no node, before any length or width check. -/
theorem calculateMerkleRoot_zero (leaf : Bytes) (proof : List Bytes) :
    calculateMerkleRoot leaf proof 0 = .error (.notAGindex 0) :=
  rfl

/-- The root index is refused as having no branch, before any length or width check. -/
theorem calculateMerkleRoot_one (leaf : Bytes) (proof : List Bytes) :
    calculateMerkleRoot leaf proof 1 = .error .rootHasNoBranch :=
  rfl

/-- Below the root, a branch of the wrong length is refused before any width check. -/
theorem calculateMerkleRoot_eq_error_of_length_ne {leaf : Bytes} {proof : List Bytes}
    {index : Nat} (two : 2 ≤ index) (length : proof.length ≠ Nat.log2 index) :
    calculateMerkleRoot leaf proof index =
      .error (.branchLength (Nat.log2 index) proof.length) := by
  simp [calculateMerkleRoot, calculateMerkleRootUnchecked, gindexLength_of_two two, length,
    Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Past the index and length checks, a leaf of the wrong width is refused before any node. -/
theorem calculateMerkleRoot_eq_error_of_leaf_size_ne {leaf : Bytes} {proof : List Bytes}
    {index : Nat} (two : 2 ≤ index) (length : proof.length = Nat.log2 index)
    (leafWidth : leaf.size ≠ bytesPerChunk) :
    calculateMerkleRoot leaf proof index = .error (.count bytesPerChunk leaf.size) := by
  simp [calculateMerkleRoot, calculateMerkleRootUnchecked_eq_ok_iff.mpr ⟨two, length, rfl⟩,
    checkChunk_eq, leafWidth, Bind.bind, Except.bind]

/-- The width checks of a branch report the first node of the wrong width. -/
private theorem checkChunks_error_of_prefix {node : Bytes} {suffix : List Bytes}
    (pre : List Bytes) (widths : ∀ n ∈ pre, n.size = bytesPerChunk)
    (nodeWidth : node.size ≠ bytesPerChunk) :
    checkChunks (pre ++ node :: suffix) = .error (.count bytesPerChunk node.size) := by
  rw [checkChunks_eq_error_iff]
  refine ⟨node, ?_, rfl⟩
  -- Every node of the prefix is 32 bytes, so the search passes over it.
  have full : pre.find? (fun n => n.size != bytesPerChunk) = none := by
    rw [List.find?_eq_none]; intro x hx; simp [widths x hx]
  simp [List.find?_append, full, nodeWidth]

/-- Past the index, length and leaf checks, the first node of the wrong width gives the error. -/
theorem calculateMerkleRoot_eq_error_of_node_size_ne {leaf node : Bytes}
    {pre suffix : List Bytes} {index : Nat}
    (two : 2 ≤ index) (length : (pre ++ node :: suffix).length = Nat.log2 index)
    (leafWidth : leaf.size = bytesPerChunk)
    (widths : ∀ n ∈ pre, n.size = bytesPerChunk) (nodeWidth : node.size ≠ bytesPerChunk) :
    calculateMerkleRoot leaf (pre ++ node :: suffix) index =
      .error (.count bytesPerChunk node.size) := by
  simp [calculateMerkleRoot, calculateMerkleRootUnchecked_eq_ok_iff.mpr ⟨two, length, rfl⟩,
    checkChunk_eq, leafWidth, checkChunks_error_of_prefix pre widths nodeWidth, Bind.bind,
    Except.bind]

end EthLib.Serialization.Ssz
