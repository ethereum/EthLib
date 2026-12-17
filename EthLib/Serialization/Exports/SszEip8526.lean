module

public import EthLib.Serialization.Exports.Ssz
public import EthLib.Serialization.Ssz.Eip8526

/-!
# `Exports.SszEip8526`

C-ABI exports for EIP-8526 SHAKE256/320 SSZ roots, chunks, generalized indices, and 40-byte proofs.
-/

public section

namespace EthLib.Serialization.Ssz.Eip8526.Exports

open EthLib.Exports (Result PyValue pyExport rejectArgument toResult)
open EthLib.Serialization.Ssz.Exports (MAX_NESTING readType readValue pathStep
  tagged natOf optionalNat boolOf strOf itemsOf pair)

/-- Parse a `HashKind` string (`"sha256"` or `"shake256_320"`). -/
def hashKindOf : PyValue → Except String HashKind
  | .str "sha256" => return .sha256
  | .str "shake256_320" => return .shake256_320
  | _ => throw "hash kind must be \"sha256\" or \"shake256_320\""

/-- Parse an optional `HashKind` (`None`, `"sha256"`, or `"shake256_320"`). -/
def optionalHashKind : PyValue → Except String (Option HashKind)
  | .none => return none
  | value => some <$> hashKindOf value

/--
Extract an optional `"hash"` tag (defaulting to `.sha256` per EIP-8526) and `"body"` payload.

Wrapper dictionaries accept only `"hash"` and `"body"`, keeping the last value for repeated keys.
-/
private def splitTagged (raw : PyValue) : Except String (HashKind × PyValue) := do
  match raw with
  | .dict entries =>
    let hasHash := entries.any (·.1 == "hash")
    let hasBody := entries.any (·.1 == "body")
    if !hasHash && !hasBody then
      throw "tagged composite dict must carry \"hash\" and \"body\""
    if entries.any (fun (k, _) => k != "hash" && k != "body") then
      throw "tagged composite dict accepts only \"hash\" and \"body\" keys"
    let lastOf (key : String) : Option PyValue :=
      entries.foldl (fun acc (k, v) => if k == key then some v else acc) none
    match lastOf "body" with
    | none => throw "tagged type dict with \"hash\" must also carry \"body\""
    | some inner =>
      match lastOf "hash" with
      | none => return (.sha256, inner)
      | some hv => return (← hashKindOf hv, inner)
  | _ => return (.sha256, raw)

/-- Read a tagged `TaggedDesc` supporting ordinary `union`, `byte` alias, and hash tags. -/
def taggedDescOf : Nat → PyValue → Except String TaggedDesc
  | 0, _ => throw "the type is nested too deeply"
  | _ + 1, .str "bool" => return .bool
  | fuel + 1, document => do
    let (key, body) ← tagged document
    let fields (raw : PyValue) : Except String (List String × List TaggedDesc) := do
      let entries ← (← itemsOf raw).toList.mapM pair
      let names ← entries.mapM fun (name, _) => strOf name
      let types ← entries.mapM fun (_, ty) => taggedDescOf fuel ty
      return (names, types)
    match key with
    | "byte" =>
      match body with
      | .none => return .uint 1
      | _ => throw "byte expects None"
    | "uint" => return .uint (← natOf body)
    | "byte_vector" => do
      let (hk, inner) ← splitTagged body
      return .byteVector hk (← natOf inner)
    | "byte_list" => do
      let (hk, inner) ← splitTagged body
      return .byteList hk (← natOf inner)
    | "bitvector" => do
      let (hk, inner) ← splitTagged body
      return .bitVector hk (← natOf inner)
    | "bitlist" => do
      let (hk, inner) ← splitTagged body
      return .bitList hk (← natOf inner)
    | "progressive_bitlist" => do
      let (hk, inner) ← splitTagged body
      return .progressiveBitList hk (← optionalNat inner)
    | "vector" => do
      let (hk, inner) ← splitTagged body
      let (element, length) ← pair inner
      return .vector hk (← taggedDescOf fuel element) (← natOf length)
    | "list" => do
      let (hk, inner) ← splitTagged body
      let (element, limit) ← pair inner
      return .list hk (← taggedDescOf fuel element) (← natOf limit)
    | "progressive_list" => do
      let (hk, inner) ← splitTagged body
      let (element, limit) ← pair inner
      return .progressiveList hk (← taggedDescOf fuel element) (← optionalNat limit)
    | "container" => do
      let (hk, inner) ← splitTagged body
      let (names, types) ← fields inner
      return .container hk names types
    | "progressive_container" => do
      let (hk, inner) ← splitTagged body
      let (active, entries) ← pair inner
      let active ← (← itemsOf active).toList.mapM boolOf
      let (names, types) ← fields entries
      return .progressiveContainer hk active names types
    | "compatible_union" => do
      let (hk, inner) ← splitTagged body
      let entries ← (← itemsOf inner).toList.mapM pair
      let selectors ← entries.mapM fun (selector, _) => natOf selector
      let options ← entries.mapM fun (_, option) => taggedDescOf fuel option
      return .compatibleUnion hk selectors options
    | "union" => do
      let (hk, inner) ← splitTagged body
      let items ← (← itemsOf inner).toList.mapM fun opt =>
        match opt with
        | .none => return none
        | ty => some <$> taggedDescOf fuel ty
      return .union hk items
    | other => throw s!"unknown tagged SSZ type \"{other}\""

/-- Parse a `TaggedDesc` and enforce well-formedness and hash homogeneity. -/
def readTaggedType (type : PyValue) : Result TaggedDesc := do
  let shape ← readValue "type" type (taggedDescOf MAX_NESTING)
  toResult "type rejected" shape.wellFormedWithHash
  return shape

/-- Resolve path steps for 40-byte generalized indices. -/
def pathSteps40 (root : Desc) (read : List PathStep) (shape : Option Desc) :
    List PyValue → Result (List PathStep)
  | [] => return read.reverse
  | part :: rest => do
    if shape.isNone then
      let _ ← toResult "path rejected"
        (getGeneralizedIndex40 root (read.reverse ++ [.position 0]))
    let step ← pathStep part
    let next := shape.bind fun s => (resolveStep40 s step).toOption.bind (·.2)
    pathSteps40 root (step :: read) next rest

/-- The 40-byte EIP-8526 SHAKE256/320 hash tree root of a value of a type. -/
def hashTreeRoot8526Of (args : PyValue × PyValue) : Result ByteArray := do
  let (type, value) := args
  let shape ← readType type
  let value ← readValue "value" value (Ssz.Exports.valueOf MAX_NESTING)
  let _ ← toResult "value rejected" (serialize shape value)
  toResult "value rejected" (hashTreeRoot8526 shape value)

/-- The 40-byte EIP-8526 SHAKE256/320 hash tree root of a value of a type. -/
@[export eth_ssz_eip8526_hash_tree_root]
def hashTreeRoot8526Export (args : PyValue) : Result PyValue := pyExport hashTreeRoot8526Of args

/-- Checked hash tree root over a `TaggedDesc` (supporting ordinary `Union` and hash tags). -/
def hashTreeRootTaggedOf (args : PyValue × PyValue × PyValue) : Result ByteArray := do
  let (type, value, reqRaw) := args
  let shape ← readTaggedType type
  let value ← readValue "value" value (Ssz.Exports.valueOf MAX_NESTING)
  let _ ← toResult "value rejected" (encodedSizeTagged shape value)
  let requested ← match optionalHashKind reqRaw with
    | .ok hk => pure hk
    | .error msg => rejectArgument "hash_kind" msg
  toResult "value rejected" (hashTreeRootWithHash shape value requested)

/-- Checked hash tree root over a `TaggedDesc`, enforcing hash homogeneity and optional override. -/
@[export eth_ssz_eip8526_hash_tree_root_tagged]
def hashTreeRootTaggedExport (args : PyValue) : Result PyValue :=
  pyExport hashTreeRootTaggedOf args

/-- The 40-byte root of 40-byte chunks, in a SHAKE256/320 tree padded to a power of two. -/
def merkleizeChunks40Of (args : List ByteArray × Option Nat) : Result ByteArray := do
  let (chunks, limit) := args
  toResult "chunks rejected" (checkChunks40 chunks)
  toResult "chunks rejected" (merkleizeBoundedUnchecked40 chunks.toArray limit)

/-- The 40-byte root of 40-byte chunks, rejecting non-40-byte chunks or undersized limits. -/
@[export eth_ssz_eip8526_merkleize_chunks]
def merkleizeChunks40Export (args : PyValue) : Result PyValue :=
  pyExport merkleizeChunks40Of args

/-- Generalized index of a path under EIP-8526 40-byte chunking. -/
def generalizedIndex40Of (args : PyValue × List PyValue) : Result Nat := do
  let (type, path) := args
  let shape ← readType type
  toResult "path rejected"
    (getGeneralizedIndex40 shape (← pathSteps40 shape [] (some shape) path))

/-- Generalized index of a path under EIP-8526 40-byte chunking. -/
@[export eth_ssz_eip8526_generalized_index]
def generalizedIndex40Export (args : PyValue) : Result PyValue :=
  pyExport generalizedIndex40Of args

/-- 40-byte Merkle branch authenticating one generalized index of a value. -/
def merkleProof40Of (args : PyValue × PyValue × Nat) : Result (List ByteArray) := do
  let (type, value, gindex) := args
  let shape ← readType type
  let value ← readValue "value" value (Ssz.Exports.valueOf MAX_NESTING)
  let _ ← toResult "value rejected" (serialize shape value)
  toResult "proof rejected" (buildProof40 shape value gindex)

/-- 40-byte Merkle branch authenticating one generalized index of a value. -/
@[export eth_ssz_eip8526_merkle_proof]
def merkleProof40Export (args : PyValue) : Result PyValue := pyExport merkleProof40Of args

/-- Verify a 40-byte Merkle branch against an expected root. -/
def verifyMerkleProof40Of (args : ByteArray × List ByteArray × Nat × ByteArray) : Result Bool := do
  let (leaf, branch, index, root) := args
  toResult "proof rejected" (verifyMerkleProof40 leaf branch index root)

/-- Verify a 40-byte Merkle branch against an expected root, rejecting non-40-byte nodes. -/
@[export eth_ssz_eip8526_verify_merkle_proof]
def verifyMerkleProof40Export (args : PyValue) : Result PyValue :=
  pyExport verifyMerkleProof40Of args

/-- Verify a typed 40-byte path proof against a `TaggedDesc`, checking traversed union selectors. -/
def verifyTaggedPath40Of
    (args : PyValue × List PyValue × ByteArray × List ByteArray × ByteArray) : Result Bool := do
  let (type, path, leaf, branch, root) := args
  let shape ← readTaggedType type
  match shape.hash? with
  | some .sha256 => toResult "type rejected" (.error Err.badDeclaration)
  | _ => pure ()
  let steps ← path.mapM pathStep
  toResult "proof rejected" (verifyTaggedPath40 shape steps leaf branch root)

/-- Verify a typed 40-byte path proof against a `TaggedDesc` and its traversed union selectors. -/
@[export eth_ssz_eip8526_verify_path]
def verifyTaggedPath40Export (args : PyValue) : Result PyValue :=
  pyExport verifyTaggedPath40Of args

/-- 40-byte Merkle multiproof authenticating several generalized indices of a value. -/
def merkleMultiproof40Of (args : PyValue × PyValue × List Nat) : Result (List ByteArray) := do
  let (type, value, indices) := args
  let shape ← readType type
  let value ← readValue "value" value (Ssz.Exports.valueOf MAX_NESTING)
  let _ ← toResult "value rejected" (serialize shape value)
  toResult "proof rejected" (buildMultiproof40 shape value indices)

/-- 40-byte Merkle multiproof authenticating several generalized indices of a value. -/
@[export eth_ssz_eip8526_merkle_multiproof]
def merkleMultiproof40Export (args : PyValue) : Result PyValue :=
  pyExport merkleMultiproof40Of args

/-- Verify a 40-byte Merkle multiproof against an expected root. -/
def verifyMerkleMultiproof40Of (args : List ByteArray × List ByteArray × List Nat × ByteArray) :
    Result Bool := do
  let (leaves, proof, indices, root) := args
  toResult "proof rejected" (verifyMerkleMultiproof40 leaves proof indices root)

/-- Verify a 40-byte Merkle multiproof against an expected root, rejecting non-40-byte nodes. -/
@[export eth_ssz_eip8526_verify_merkle_multiproof]
def verifyMerkleMultiproof40Export (args : PyValue) : Result PyValue :=
  pyExport verifyMerkleMultiproof40Of args

end EthLib.Serialization.Ssz.Eip8526.Exports
