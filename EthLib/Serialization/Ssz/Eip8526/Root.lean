module

public import EthLib.Serialization.Ssz.Codec.Root
public import EthLib.Serialization.Ssz.Eip8526.Packing
public import EthLib.Serialization.Ssz.Eip8526.Tagged

/-!
# EIP-8526 Merkle layouts and roots

SHAKE256/320 SSZ layouts and roots over `Desc` and `TaggedDesc`, including ordinary `Union`.

Source: [EIP-8526 SHAKE256/320 draft (ethereum/EIPs#12937, 2a471bdce)][spec].

[spec]: https://github.com/etan-status/EIPs/blob/2a471bdce7a50aaf3d139969b4d2d95eb8d54fb0/EIPS/eip-8526.md
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

/-- Single 40-byte leaf layout for a basic value (`bool` or `uintN`). -/
def fixedLeaf40 (shape : Desc) (value : Value) : Except Err MerkleLayout := do
  let encoded ← serialize shape value
  let chunk ← padToChunk40 encoded
  return .packing #[chunk] (some 1)

/-- 40-byte sequence layout with whole-element packing for basic elements. -/
def sequenceLayout40 (element : Desc) (elements : List Value) (positions : Option Nat)
    (mixin : Option Bytes := none) : Except Err MerkleLayout := do
  if element.isBasic then
    let chunks ← packBasic40 element elements
    let capacity ← match positions with
      | none => pure none
      | some count => some <$> chunksForBasic40 element count
    return .packing chunks capacity mixin
  return .nesting (elements.map fun value => some (element, value)) positions mixin

/-- How one value merkleizes under EIP-8526 SHAKE256/320: leaves, capacity, and mix-in word. -/
def merkleLayout8526 (shape : Desc) (value : Value) : Except Err MerkleLayout :=
  match shape, value with
  | .bool, _ | .uint _, _ => fixedLeaf40 shape value
  | .byteVector length, .bytes data => do
    if data.size != length then throw (.scope length data.size)
    return .packing (packBytes40 data) (some (chunksForBytes40 length))
  | .byteList limit, .bytes data => do
    if data.size > limit then throw (.overLimit limit data.size)
    return .packing (packBytes40 data) (some (chunksForBytes40 limit)) (← lengthWord40 data.size)
  | .bitVector length, .bits data => do
    if data.size != length then throw (.scope length data.size)
    return .packing (packBits40 data) (some (chunksForBits40 length))
  | .bitList limit, .bits data => do
    if data.size > limit then throw (.overLimit limit data.size)
    return .packing (packBits40 data) (some (chunksForBits40 limit)) (← lengthWord40 data.size)
  | .progressiveBitList limit, .bits data => do
    boundCheck limit data.size
    return .packing (packBits40 data) none (← lengthWord40 data.size)
  | .vector element length, .seq elements => do
    if elements.length != length then throw (.scope length elements.length)
    sequenceLayout40 element elements (some length)
  | .list element limit, .seq elements => do
    if elements.length > limit then throw (.overLimit limit elements.length)
    sequenceLayout40 element elements (some limit) (← lengthWord40 elements.length)
  | .progressiveList element limit, .seq elements => do
    boundCheck limit elements.length
    sequenceLayout40 element elements none (← lengthWord40 elements.length)
  | .container _ fields, .seq values => do
    if fields.length != values.length then throw .typeMismatch
    return .nesting ((fields.zip values).map some) (some fields.length)
  | .progressiveContainer active _ fields, .seq values => do
    return .nesting (← layoutSlots active fields values) none (← activeFieldsWord40 active)
  | .compatibleUnion selectors options, .union selector data => do
    let chosen ← lookupOption selectors options selector
    return .nesting [some (chosen, data)] (some 1) (← selectorWord40 selector)
  | _, _ => .error .typeMismatch

/-- Materialize a half-open range of 40-byte leaves, resolving inactive slots to `zeroChunk40`. -/
def layoutChunksWith40 (root : Desc → Value → Except Err Bytes) (layout : MerkleLayout)
    (start : Nat := 0) (stop : Option Nat := none) : Except Err (Array Bytes) := do
  let last := stop.getD layout.leaves.count
  match layout.leaves with
  | .packed chunks => return chunks.extract start last
  | .nested values =>
    let slots := (values.drop start).take (last - start)
    let chunks ← slots.mapM fun slot =>
      match slot with
      | none => pure zeroChunk40
      | some (shape, value) => root shape value
    return chunks.toArray

/-- EIP-8526 SHAKE256/320 hash tree root under an explicit structural budget. -/
def hashTreeRoot8526At : Nat → Desc → Value → Except Err Bytes
  | 0, _, _ => throw .proofIncomplete
  | budget + 1, shape, value => do
    let layout ← merkleLayout8526 shape value
    let chunks ← layoutChunksWith40 (hashTreeRoot8526At budget) layout
    let root ← match layout.limit with
      | none => pure (merkleizeProgressiveUnchecked40 chunks.toList)
      | some capacity => merkleizeBoundedUnchecked40 chunks (some capacity)
    match layout.mixin with
    | none => return root
    | some word => return mixIn40 root word
termination_by structural budget _ _ => budget

/-- EIP-8526 SHAKE256/320 hash tree root of a value against a `Desc`. -/
def hashTreeRoot8526 (shape : Desc) (value : Value) : Except Err Bytes :=
  hashTreeRoot8526At shape.nesting shape value

/-- Place field values at active positions for a tagged progressive container. -/
def placeTaggedSlots : List Bool → List (TaggedDesc × Value) →
    Except Err (List (Option (TaggedDesc × Value)))
  | [], [] => .ok []
  | false :: active, fields => do
    return none :: (← placeTaggedSlots active fields)
  | true :: active, field :: fields => do
    return some field :: (← placeTaggedSlots active fields)
  | _, _ => .error .badDeclaration

/-- Root a validated `TaggedDesc` (including ordinary `Union`) under an explicit budget. -/
def hashTreeRootTaggedAt : Nat → HashKind → TaggedDesc → Value → Except Err Bytes
  | 0, _, _, _ => throw .proofIncomplete
  | budget + 1, hash, shape, value => do
    match shape.erase? with
    | some erased =>
      match hash with
      | .sha256 => hashTreeRoot erased value
      | .shake256_320 => hashTreeRoot8526 erased value
    | none =>
      let zeroNode := match hash with | .sha256 => zeroChunk | .shake256_320 => zeroChunk40
      let mixWord (r w : Bytes) : Bytes :=
        match hash with | .sha256 => combine r w | .shake256_320 => mixIn40 r w
      let merkleBounded (chunks : Array Bytes) (cap : Nat) : Except Err Bytes :=
        match hash with
        | .sha256 => merkleizeBoundedUnchecked chunks (some cap)
        | .shake256_320 => merkleizeBoundedUnchecked40 chunks (some cap)
      let merkleProg (chunks : List Bytes) : Bytes :=
        match hash with
        | .sha256 => merkleizeProgressiveUnchecked chunks
        | .shake256_320 => merkleizeProgressiveUnchecked40 chunks
      let lenWord (n : Nat) : Except Err Bytes :=
        match hash with | .sha256 => lengthWord n | .shake256_320 => lengthWord40 n
      let activeWord (bits : List Bool) : Except Err Bytes :=
        match hash with
        | .sha256 => activeFieldsWord bits
        | .shake256_320 => activeFieldsWord40 bits
      let selWord (sel : Nat) : Except Err Bytes :=
        match hash with | .sha256 => selectorWord sel | .shake256_320 => selectorWord40 sel
      let unionSelWord (sel : Nat) : Except Err Bytes := do
        if maxSelector < sel then throw (.unionSelectorRange sel 0 maxSelector)
        lenWord sel
      match shape, value with
      | .compatibleUnion _ sels opts, .union selector data => do
        let chosen ← lookupTaggedOption sels opts selector
        let innerRoot ← hashTreeRootTaggedAt budget hash chosen data
        return mixWord innerRoot (← selWord selector)
      | .union _ options, .union selector data => do
        match options[selector]? with
        | none => throw (.unknownSelector selector)
        | some none =>
          match data with
          | .seq [] => return mixWord zeroNode (← unionSelWord selector)
          | _ => throw .typeMismatch
        | some (some inner) =>
          let innerRoot ← hashTreeRootTaggedAt budget hash inner data
          return mixWord innerRoot (← unionSelWord selector)
      | .vector _ elem length, .seq elements => do
        if elements.length != length then throw (.scope length elements.length)
        let roots ← elements.mapM (hashTreeRootTaggedAt budget hash elem)
        merkleBounded roots.toArray length
      | .list _ elem limit, .seq elements => do
        if elements.length > limit then throw (.overLimit limit elements.length)
        let roots ← elements.mapM (hashTreeRootTaggedAt budget hash elem)
        let root ← merkleBounded roots.toArray limit
        return mixWord root (← lenWord elements.length)
      | .progressiveList _ elem limit, .seq elements => do
        boundCheck limit elements.length
        let roots ← elements.mapM (hashTreeRootTaggedAt budget hash elem)
        return mixWord (merkleProg roots) (← lenWord elements.length)
      | .container _ _ fields, .seq values => do
        if fields.length != values.length then throw .typeMismatch
        let roots ← (fields.zip values).mapM fun (f, v) => hashTreeRootTaggedAt budget hash f v
        merkleBounded roots.toArray fields.length
      | .progressiveContainer _ active _ fields, .seq values => do
        if fields.length != values.length then throw .typeMismatch
        let slots ← placeTaggedSlots active (fields.zip values)
        let roots ← slots.mapM fun slot =>
          match slot with
          | none => pure zeroNode
          | some (f, v) => hashTreeRootTaggedAt budget hash f v
        return mixWord (merkleProg roots) (← activeWord active)
      | _, _ => throw .typeMismatch
termination_by structural budget _ _ _ => budget

/-- Checked hash tree root over a `TaggedDesc`, enforcing hash homogeneity and optional override. -/
def hashTreeRootWithHash (shape : TaggedDesc) (value : Value)
    (requested : Option HashKind := none) : Except Err Bytes := do
  let hash ← shape.resolveHash requested
  hashTreeRootTaggedAt shape.nesting hash shape value

end EthLib.Serialization.Ssz.Eip8526
