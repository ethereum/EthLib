module

public import EthLib.Serialization.Ssz.Codec.Proof
public import EthLib.Serialization.Ssz.Eip8526.Root

/-!
# EIP-8526 generalized indices, Merkle proofs, and multiproofs

40-byte item positions, generalized indices, branch/multiproof construction, and verification.

Source: [EIP-8526 SHAKE256/320 draft (ethereum/EIPs#12937, 2a471bdce)][spec].

[spec]: https://github.com/etan-status/EIPs/blob/2a471bdce7a50aaf3d139969b4d2d95eb8d54fb0/EIPS/eip-8526.md
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

/-- Chunk index and byte range of one step inside a 40-byte SSZ type. -/
def getItemPosition40 (shape : Desc) (step : PathStep) : Except Err ChunkPosition := do
  let child ← shape.elementType step
  let width := itemLength40 child
  match shape, step with
  | .progressiveContainer active names _, step =>
    return ⟨← layoutPosition active (← fieldOrdinal names step), 0, width⟩
  | .container names _, step =>
    return ⟨← fieldOrdinal names step, 0, width⟩
  | _, .field _ => throw .notAPosition
  | _, .position pos =>
    match ← shape.positionCount with
    | some count => if pos ≥ count then throw (.noSuchPosition pos)
    | none => pure ()
    match shape with
    | .bitVector _ | .bitList _ | .progressiveBitList _ =>
      return ⟨pos / bitsPerChunk40, 0, 0⟩
    | _ =>
      if child.isBasic then
        let perChunk := bytesPerChunk40 / width
        let offset := (pos % perChunk) * width
        return ⟨pos / perChunk, offset, offset + width⟩
      else
        return ⟨pos, 0, bytesPerChunk40⟩
  | _, _ => throw .notSteppable

/-- Relative generalized index and child type of one non-union step under 40-byte chunking. -/
def resolveChild40 (shape : Desc) (step : PathStep) : Except Err (Nat × Option Desc) := do
  let child ← shape.elementType step
  let placed ← getItemPosition40 shape step
  match shape with
  | .progressiveContainer _ _ _ | .progressiveList _ _ | .progressiveBitList _ =>
    return (progressiveChunkGindex placed.chunk, some child)
  | _ =>
    let leaf := nextPow2 (← chunkCount40 shape) + placed.chunk
    let index ← match shape with
      | .list _ _ | .byteList _ | .bitList _ => gindexConcat 2 leaf
      | _ => pure leaf
    return (index, some child)

/-- One path step's relative generalized index and child type under 40-byte chunking. -/
def resolveStep40 (shape : Desc) (step : PathStep) : Except Err (Nat × Option Desc) := do
  match shape with
  | .bool | .uint _ => throw .noParts
  | _ => pure ()
  match step with
  | .length | .activeFields | .selector =>
    if !shape.mixesIn step then throw .noMixin
    return (3, none)
  | .field _ =>
    match shape with
    | .compatibleUnion _ _ => throw .notAPosition
    | _ => resolveChild40 shape step
  | .position ordinal =>
    match shape with
    | .compatibleUnion selectors options =>
      match selectors.idxOf? ordinal with
      | none => throw (.noSuchOption ordinal)
      | some slot =>
        match options[slot]? with
        | none => throw .badDeclaration
        | some child => return (2, some child)
    | _ => resolveChild40 shape step

/-- Resolve a path to its generalized index under 40-byte chunking. -/
def getGeneralizedIndex40 (shape : Desc) : List PathStep → Except Err Nat
  | [] => .ok 1
  | step :: rest => do
    let (index, target) ← resolveStep40 shape step
    match target with
    | none => if rest.isEmpty then return index else throw .noPartsMixin
    | some child => gindexConcat index (← getGeneralizedIndex40 child rest)

/-- Progressive 40-byte merkleization starting from an arbitrary initial level capacity. -/
def merkleizeProgressiveFrom40 (chunks : Array Bytes) (capacity : Nat) : Bytes :=
  let rec go (list : List Bytes) (cap : Nat) (hcap : 0 < cap) : Bytes :=
    if h : list.isEmpty then zeroChunk40
    else
      let here := subtreeAt40 (list.take cap).toArray (depthFor cap) 0
      let rest := go (list.drop cap) (cap * 4) (by omega)
      combine40 here rest
  termination_by list.length
  decreasing_by
    have hne : 0 < list.length := by cases list <;> simp_all
    simp only [List.length_drop]
    omega
  if h : 0 < capacity then go chunks.toList capacity h
  else zeroChunk40

/-- Leaves in a half-open range under an explicit structural budget for 40-byte trees. -/
def layoutChunksAt40 (budget : Nat) (layout : MerkleLayout)
    (start : Nat := 0) (stop : Option Nat := none) : Except Err (Array Bytes) :=
  layoutChunksWith40 (hashTreeRoot8526At budget) layout start stop

mutual

/-- Root of the 40-byte subtree at one generalized index of a value, under a budget. -/
def nodeRootAt40 : Nat → Desc → Value → Nat → Except Err Bytes
  | 0, _, _, _ => .error .proofIncomplete
  | budget + 1, shape, value, index => do
    if index < 1 then throw (.notAGindex index)
    if index == 1 then return (← hashTreeRoot8526 shape value)
    layoutNodeRoot40 budget (← merkleLayout8526 shape value) index
termination_by budget => (budget, 0)

/-- Root of the 40-byte node at an index below the root of a value, against its layout. -/
def layoutNodeRoot40 (budget : Nat) (layout : MerkleLayout) (index : Nat) : Except Err Bytes := do
  let full ← gindexLength index
  let depth := if layout.mixin.isSome then full - 1 else full
  match layout.mixin with
  | some word =>
    if gindexBit index depth then
      if depth != 0 then throw .pathIntoMixin
      return word
  | none => pure ()
  match layout.limit with
  | some capacity => boundedNode40 budget layout index depth 0 capacity
  | none => progressiveNode40 budget layout index depth 0 1
termination_by (budget, 3)

/-- Root of a 40-byte node inside a bounded subtree or nested below one of its leaves. -/
def boundedNode40 (budget : Nat) (layout : MerkleLayout)
    (index depth leavesFrom capacity : Nat) : Except Err Bytes := do
  let width := nextPow2 capacity
  let treeDepth := Nat.log2 width
  if depth ≤ treeDepth then
    let span := width >>> depth
    let start := leavesFrom + gindexBelow index depth * span
    let chunks ← layoutChunksAt40 budget layout start (some (start + span))
    merkleizeBoundedUnchecked40 chunks (some span)
  else
    let below := depth - treeDepth
    let leaf := leavesFrom + gindexBelow (index >>> below) treeDepth
    match layout.leaves with
    | .packed _ => throw .pathIntoPacked
    | .nested values =>
      match values[leaf]? with
      | some (some (nestedShape, nestedValue)) =>
        nodeRootAt40 budget nestedShape nestedValue (gindexRebase index below)
      | _ => throw .pathIntoGap
termination_by (budget, 1)

/-- Root of a 40-byte node inside a progressive spine level or its remaining suffix. -/
def progressiveNode40 (budget : Nat) (layout : MerkleLayout)
    (index depth start capacity : Nat) : Except Err Bytes := do
  let stop ← spineWalk layout.leaves.count index depth start capacity
  if stop.turnedLeft then
    boundedNode40 budget layout index stop.depth stop.leavesFrom stop.capacity
  else
    let rest ← layoutChunksAt40 budget layout stop.leavesFrom
    return merkleizeProgressiveFrom40 rest stop.capacity
termination_by (budget, 2)

end

/-- Root of the 40-byte subtree at one generalized index of a value. -/
def nodeRoot40 (shape : Desc) (value : Value) (index : Nat) : Except Err Bytes :=
  nodeRootAt40 (shape.nesting + index) shape value index

/-- Roots of several 40-byte nodes of a value, laying the top level out once. -/
def nodeRoots40 (shape : Desc) (value : Value) (indices : List Nat) : Except Err (List Bytes) :=
  let laid := merkleLayout8526 shape value
  indices.mapM fun index =>
    if index ≤ 1 then nodeRoot40 shape value index
    else do layoutNodeRoot40 (shape.nesting + index - 1) (← laid) index

/-- Build a 40-byte Merkle branch authenticating one generalized index (`≥ 1`) of a value. -/
def buildProof40 (shape : Desc) (value : Value) (index : Nat) : Except Err (List Bytes) := do
  let _ ← nodeRoot40 shape value index
  if index == 1 then return []
  nodeRoots40 shape value (← getBranchIndices index)

/-- Build a 40-byte Merkle multiproof authenticating several generalized indices of a value. -/
def buildMultiproof40 (shape : Desc) (value : Value) (indices : List Nat) :
    Except Err (List Bytes) := do
  let _ ← nodeRoots40 shape value indices
  if indices == [1] then return []
  nodeRoots40 shape value (← getHelperIndices indices)

/-- Climb a single 40-byte branch from leaf to root using SHAKE256/320. -/
def climbBranch40 (index level : Nat) (node : Bytes) (proof : List Bytes) : Bytes :=
  (climbBranchM (m := Id) shake256_320 index level node proof).run

/-- Depth of a generalized index `≥ 1`, returning 0 for root index 1. -/
def gindexDepth40 (index : Nat) : Except Err Nat :=
  if index < 1 then .error (.notAGindex index)
  else if index == 1 then .ok 0
  else gindexLength index

/-- Rebuild a 40-byte root from one leaf and its branch without width checks. -/
def calculateMerkleRootUnchecked40 (leaf : Bytes) (proof : List Bytes) (index : Nat) :
    Except Err Bytes := do
  let depth ← gindexDepth40 index
  if proof.length != depth then throw (.branchLength depth proof.length)
  return climbBranch40 index 0 leaf proof

/-- Rebuild a 40-byte root from one leaf and its branch, checking widths before hashing. -/
def calculateMerkleRoot40 (leaf : Bytes) (proof : List Bytes) (index : Nat) :
    Except Err Bytes := do
  checkChunk40 leaf
  checkChunks40 proof
  calculateMerkleRootUnchecked40 leaf proof index

/-- Verify a 40-byte Merkle branch against an expected 40-byte root. -/
def verifyMerkleProof40 (leaf : Bytes) (proof : List Bytes) (index : Nat) (root : Bytes) :
    Except Err Bool := do
  checkChunk40 root
  let rebuilt ← calculateMerkleRoot40 leaf proof index
  return rebuilt == root

/-- Node hash for 40-byte multiproof reconstruction. -/
abbrev sszNodeHash40 : Cryptography.Merkle.Position → Bytes → Bytes → Id Bytes :=
  fun _ => combineM shake256_320

/-- Rebuild a 40-byte root from leaves and helpers without width checks. -/
def calculateMultiMerkleRootUnchecked40 (leaves proof : List Bytes) (indices : List Nat) :
    Except Err Bytes := do
  if leaves.length != indices.length then throw (.leafCount indices.length leaves.length)
  if indices == [1] then
    if !proof.isEmpty then throw (.proofLength 0 proof.length)
    match leaves with
    | [leaf] => return leaf
    | _ => throw (.leafCount 1 leaves.length)
  let (height, opened) ← claimPositions indices
  let helpers := Cryptography.Merkle.helpers height opened
  if proof.length != helpers.length then throw (.proofLength helpers.length proof.length)
  match (Cryptography.Merkle.rebuild sszNodeHash40
      (opened.zip leaves ++ helpers.zip proof) height).run with
  | some root => return root
  | none => throw .proofIncomplete

/-- Rebuild a 40-byte root from leaves and helpers, checking widths before hashing. -/
def calculateMultiMerkleRoot40 (leaves proof : List Bytes) (indices : List Nat) :
    Except Err Bytes := do
  checkChunks40 leaves
  checkChunks40 proof
  calculateMultiMerkleRootUnchecked40 leaves proof indices

/-- Verify a 40-byte Merkle multiproof against an expected 40-byte root. -/
def verifyMerkleMultiproof40 (leaves proof : List Bytes) (indices : List Nat) (root : Bytes) :
    Except Err Bool := do
  checkChunk40 root
  let rebuilt ← calculateMultiMerkleRoot40 leaves proof indices
  return rebuilt == root

/-- Union selector that a typed path proof must authenticate at an absolute generalized index. -/
structure SelectorClaim where
  /-- Absolute generalized index of the union's selector word. -/
  index : Nat
  /-- Expected selector byte (`0..127` for `Union`, `1..127` for `CompatibleUnion`). -/
  selector : Nat
  /-- Whether selector 0 is permitted (ordinary `Union`) or only `1..127` (`CompatibleUnion`). -/
  allowZero : Bool := false
  deriving Repr, BEq, Inhabited

/-- Resolved generalized index of a typed path together with all traversed union selectors. -/
structure ResolvedPath40 where
  /-- Absolute generalized index of the target node. -/
  index : Nat
  /-- Union selector claims encountered along the path. -/
  selectors : List SelectorClaim
  deriving Repr, BEq, Inhabited

/-- Resolve a path through a `Desc` and collect every `CompatibleUnion` selector claim along it. -/
def resolvePath40 (shape : Desc) (path : List PathStep) : Except Err ResolvedPath40 :=
  let rec go (current : Desc) (prefixIdx : Nat) : List PathStep → Except Err ResolvedPath40
    | [] => .ok ⟨prefixIdx, []⟩
    | step :: rest => do
      let (relIdx, target) ← resolveStep40 current step
      let nextIdx ← gindexConcat prefixIdx relIdx
      let claim? : List SelectorClaim :=
        match current, step with
        | .compatibleUnion _ _, .position sel =>
          match gindexConcat prefixIdx 3 with
          | .ok selIdx => [⟨selIdx, sel, false⟩]
          | .error _ => []
        | _, _ => []
      match target with
      | none =>
        if rest.isEmpty then return ⟨nextIdx, claim?⟩
        else throw .noPartsMixin
      | some child =>
        let tail ← go child nextIdx rest
        return ⟨tail.index, claim? ++ tail.selectors⟩
  go shape 1 path

/-- Whether a `TaggedDesc` supports a reserved mixin step. -/
def TaggedDesc.mixesIn : TaggedDesc → PathStep → Bool
  | .list _ _ _, .length | .byteList _ _, .length | .bitList _ _, .length
  | .progressiveList _ _ _, .length | .progressiveBitList _ _, .length => true
  | .progressiveContainer _ _ _ _, .activeFields => true
  | .compatibleUnion _ _ _, .selector | .union _ _, .selector => true
  | _, _ => false

/-- One path step on a `TaggedDesc` under EIP-8526 40-byte chunking, supporting ordinary `Union`. -/
def resolveTaggedStep40 (shape : TaggedDesc) (step : PathStep) :
    Except Err (Nat × Option TaggedDesc × List (Nat × Nat × Bool)) := do
  match shape with
  | .bool | .uint _ => throw .noParts
  | _ => pure ()
  match step with
  | .length | .activeFields | .selector =>
    if !shape.mixesIn step then throw .noMixin
    return (3, none, [])
  | _ =>
    match shape.erase? with
    | some erased =>
      let (relIdx, target?) ← resolveStep40 erased step
      let claim := match shape, step with
        | .compatibleUnion _ _ _, .position sel => [(3, sel, false)]
        | _, _ => []
      let hash := match shape.hash? with | some h => h | none => .shake256_320
      return (relIdx, target?.map (TaggedDesc.ofDesc hash), claim)
    | none =>
      match shape, step with
      | .union _ opts, .position sel =>
        match opts[sel]? with
        | none => throw (.noSuchOption sel)
        | some none => return (2, none, [(3, sel, true)])
        | some (some inner) => return (2, some inner, [(3, sel, true)])
      | .union _ _, .field _ => throw .notAPosition
      | .compatibleUnion _ sels opts, .position sel =>
        match sels.idxOf? sel with
        | none => throw (.noSuchOption sel)
        | some slot =>
          match opts[slot]? with
          | none => throw .badDeclaration
          | some child => return (2, some child, [(3, sel, false)])
      | .compatibleUnion _ _ _, .field _ => throw .notAPosition
      | .container _ names fields, step => do
        let ord ← fieldOrdinal names step
        match fields[ord]? with
        | none => throw .badDeclaration
        | some child =>
          let leaf := nextPow2 fields.length + ord
          return (leaf, some child, [])
      | .progressiveContainer _ active names fields, step => do
        let ord ← fieldOrdinal names step
        let pos ← layoutPosition active ord
        match fields[ord]? with
        | none => throw .badDeclaration
        | some child => return (progressiveChunkGindex pos, some child, [])
      | .vector _ elem length, .position pos =>
        if pos ≥ length then throw (.noSuchPosition pos)
        return (nextPow2 length + pos, some elem, [])
      | .list _ elem limit, .position pos =>
        if pos ≥ limit then throw (.noSuchPosition pos)
        let leaf := nextPow2 limit + pos
        return (← gindexConcat 2 leaf, some elem, [])
      | .progressiveList _ elem _, .position pos =>
        return (progressiveChunkGindex pos, some elem, [])
      | _, _ => throw .notSteppable

/-- Resolve a path through a `TaggedDesc` (including `Union`) and collect selector claims. -/
def resolveTaggedPath40 (shape : TaggedDesc) (path : List PathStep) :
    Except Err ResolvedPath40 := do
  let _ ← shape.resolveHash (some .shake256_320)
  let rec go (current : TaggedDesc) (prefixIdx : Nat) :
      List PathStep → Except Err ResolvedPath40
    | [] => .ok ⟨prefixIdx, []⟩
    | step :: rest => do
      let (relIdx, target, relClaims) ← resolveTaggedStep40 current step
      let nextIdx ← gindexConcat prefixIdx relIdx
      let claims ← relClaims.mapM fun (relSel, sel, allowZero) => do
        let absSel ← gindexConcat prefixIdx relSel
        return ⟨absSel, sel, allowZero⟩
      match target with
      | none =>
        if rest.isEmpty then return ⟨nextIdx, claims⟩
        else throw .noPartsMixin
      | some child =>
        let tail ← go child nextIdx rest
        return ⟨tail.index, claims ++ tail.selectors⟩
  go shape 1 path

/-- Verify a resolved typed path proof, checking the target chunk and every union selector claim. -/
def verifyResolvedPath40 (resolved : ResolvedPath40)
    (leaf : Bytes) (proof : List Bytes) (root : Bytes) : Except Err Bool := do
  let ok ← verifyMerkleProof40 leaf proof resolved.index root
  if !ok then return false
  if resolved.selectors.isEmpty then return true
  if resolved.index == 1 then return false
  let branchIndices ← getBranchIndices resolved.index
  let pairs := branchIndices.zip proof
  let checkClaim (claim : SelectorClaim) : Except Err Bool := do
    let expected ←
      if claim.allowZero then unionSelectorWord40 claim.selector
      else selectorWord40 claim.selector
    match pairs.find? (fun p => p.1 == claim.index) with
    | some (_, node) => return node == expected
    | none => return false
  let results ← resolved.selectors.mapM checkClaim
  return results.all id

/--
Verify a typed path proof against a `Desc`, checking traversed `CompatibleUnion` selectors.

For list positions, this authenticates the 40-byte chunk at that tree slot, even if zero-padded.

Applications proving element membership must also authenticate the list length at `__len__`.
-/
def verifyPath40 (shape : Desc) (path : List PathStep)
    (leaf : Bytes) (proof : List Bytes) (root : Bytes) : Except Err Bool := do
  let resolved ← resolvePath40 shape path
  verifyResolvedPath40 resolved leaf proof root

/--
Verify a typed path proof against a `TaggedDesc`, supporting `Union` and `CompatibleUnion`.

For list positions, this authenticates the 40-byte chunk at that tree slot, even if zero-padded.

Applications proving element membership must also authenticate the list length at `__len__`.
-/
def verifyTaggedPath40 (shape : TaggedDesc) (path : List PathStep)
    (leaf : Bytes) (proof : List Bytes) (root : Bytes) : Except Err Bool := do
  let resolved ← resolveTaggedPath40 shape path
  verifyResolvedPath40 resolved leaf proof root

end EthLib.Serialization.Ssz.Eip8526
