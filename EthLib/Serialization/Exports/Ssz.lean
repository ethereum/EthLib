module

public import EthLib.Base.Exports.PyValue
public import EthLib.Serialization.Ssz.Codec.Json
public import EthLib.Serialization.Ssz.Codec.Proof
public import EthLib.Serialization.Ssz.Codec.Root
public import EthLib.Serialization.Ssz.Type.Valid

/-!
# `Exports.Ssz`

C-ABI exports for SSZ, callable from the Python C extension.

A type and a value cross the boundary as Python values in their tagged form.

A tagged form is a `dict` of one key, the name of a constructor.

The type `bool` is the exception: it is a `str`.

A rejected input comes back as the code of its error and a message that names the fault.

A value that names no type or value, or an argument of another form, has code 0.
-/

public section

namespace EthLib.Serialization.Ssz.Exports

open EthLib.Exports (UnreadArgument ExportError Result PyValue pyExport rejectArgument toPy
  toResult)

/-- The deepest nesting of types or values that the exports read.

From Python the converter bounds the nesting first, at 64 levels below an argument. -/
def MAX_NESTING : Nat := 256

/-- The key and the value of a `dict` with one key.

A key given more than once keeps its last value, as in a JSON object. -/
def tagged : PyValue → Except String (String × PyValue)
  | .dict entries =>
    match entries.back? with
    | some (key, value) =>
      if entries.all (·.1 == key) then return (key, value)
      else throw "expected an object with one key"
    | none => throw "expected an object with one key"
  | _ => throw "expected an object with one key"

/-- A natural number, from an `int`. -/
def natOf : PyValue → Except String Nat
  | .int n => return n
  | _ => throw "Natural number expected"

/-- A natural number, or none for `None` and for an error inside a result.

JSON wrote both of them as `null`. -/
def optionalNat : PyValue → Except String (Option Nat)
  | .none | .failure _ => return none
  | value => some <$> natOf value

/-- A boolean, from `False` or `True`. -/
def boolOf : PyValue → Except String Bool
  | .false => return false
  | .true => return true
  | _ => throw "Bool expected"

/-- A text, from a `str`, or the `0x` and hex of a `bytes`. -/
def strOf : PyValue → Except String String
  | .str s => return s
  | .bytes data => return Base.hexString data.toList
  | _ => throw "String expected"

/-- The items of a `list` or a `tuple`. -/
def itemsOf : PyValue → Except String (Array PyValue)
  | .list items | .tuple items => return items
  | _ => throw "array expected"

/-- The items of a `list` or a `tuple` of exactly two items. -/
def pair (value : PyValue) : Except String (PyValue × PyValue) := do
  match ← itemsOf value with
  | #[first, second] => return (first, second)
  | _ => throw "expected an array of two elements"

/-- The type that a tagged value names, reading at most `fuel` levels of nesting. -/
def descOf : Nat → PyValue → Except String Desc
  | 0, _ => throw "the type is nested too deeply"
  -- The type `bool` is the `str` that names it.
  | _ + 1, .str "bool" => return .bool
  | fuel + 1, document => do
    -- Every other type is a tagged `dict`.
    let (key, body) ← tagged document
    let fields (body : PyValue) : Except String (List String × List Desc) := do
      let entries ← (← itemsOf body).toList.mapM pair
      let names ← entries.mapM fun (name, _) => strOf name
      let types ← entries.mapM fun (_, type) => descOf fuel type
      return (names, types)
    match key with
    | "uint" => return .uint (← natOf body)
    | "byte_vector" => return .byteVector (← natOf body)
    | "byte_list" => return .byteList (← natOf body)
    | "bitvector" => return .bitVector (← natOf body)
    | "bitlist" => return .bitList (← natOf body)
    | "progressive_bitlist" => return .progressiveBitList (← optionalNat body)
    | "vector" => do
      let (element, length) ← pair body
      return .vector (← descOf fuel element) (← natOf length)
    | "list" => do
      let (element, limit) ← pair body
      return .list (← descOf fuel element) (← natOf limit)
    | "progressive_list" => do
      let (element, limit) ← pair body
      return .progressiveList (← descOf fuel element) (← optionalNat limit)
    | "container" => do
      let (names, types) ← fields body
      return .container names types
    | "progressive_container" => do
      let (active, entries) ← pair body
      let active ← (← itemsOf active).toList.mapM boolOf
      let (names, types) ← fields entries
      return .progressiveContainer active names types
    | "compatible_union" => do
      let entries ← (← itemsOf body).toList.mapM pair
      let selectors ← entries.mapM fun (selector, _) => natOf selector
      let options ← entries.mapM fun (_, option) => descOf fuel option
      return .compatibleUnion selectors options
    -- The byte alias is the one-byte integer, which the JSON mapping spells apart.
    | "byte" => match body with
      | .none | .failure _ => return .uint 1
      | _ => throw "the byte alias takes None"
    | _ => throw s!"unknown SSZ type {key}"

/-- Where a type in its tagged form spells the byte alias, reading at most `fuel` levels.

A type that `descOf` reads has one spelling for each declaration it holds. -/
def spellingOf : Nat → PyValue → Spelling
  | 0, _ => .opaque
  | fuel + 1, document =>
    match tagged document with
    | .ok ("byte", _) => .byte
    | .ok ("vector", body) | .ok ("list", body) | .ok ("progressive_list", body) =>
      match pair body with
      | .ok (element, _) => .plain [spellingOf fuel element]
      | .error _ => .opaque
    | .ok ("container", body) =>
      match itemsOf body with
      | .ok entries => .plain (entries.toList.map fun entry =>
          match pair entry with
          | .ok (_, type) => spellingOf fuel type
          | .error _ => .opaque)
      | .error _ => .opaque
    | .ok ("progressive_container", body) =>
      match pair body with
      | .ok (_, fields) =>
        match itemsOf fields with
        | .ok entries => .plain (entries.toList.map fun entry =>
            match pair entry with
            | .ok (_, type) => spellingOf fuel type
            | .error _ => .opaque)
        | .error _ => .opaque
      | .error _ => .opaque
    | .ok ("compatible_union", body) =>
      match itemsOf body with
      | .ok entries => .plain (entries.toList.map fun entry =>
          match pair entry with
          | .ok (_, type) => spellingOf fuel type
          | .error _ => .opaque)
      | .error _ => .opaque
    | _ => .opaque

/-- The value that a tagged value writes, reading at most `fuel` levels of nesting.

Bytes given as `bytes` are taken as they are, and bytes given as text are read from hex. -/
def valueOf : Nat → PyValue → Except String Value
  | 0, _ => throw "the value is nested too deeply"
  | fuel + 1, document => do
    let (key, body) ← tagged document
    match key, body with
    | "bool", body => return .bool (← boolOf body)
    -- An integer is an `int`.
    | "uint", body => return .uint (← natOf body)
    | "bytes", .bytes data => return .bytes data
    | "bytes", body => do
      match ofHex (← strOf body) with
      | .ok data => return .bytes data
      | .error _ => throw "bytes must be 0x and hex digits"
    | "bits", body => return .bits (← (← itemsOf body).mapM boolOf)
    | "seq", body => return .seq (← (← itemsOf body).toList.mapM (valueOf fuel))
    | "union", body => do
      let (selector, data) ← pair body
      return .union (← natOf selector) (← valueOf fuel data)
    | _, _ => throw s!"unknown SSZ value {key}"

mutual

/-- A value in the tagged form that the value reader takes, with bytes as `0x` and hex. -/
def pyOfValue : Value → PyValue
  | .bool b => .dict #[("bool", toPy b)]
  | .uint n => .dict #[("uint", .int n)]
  | .bytes data => .dict #[("bytes", .str (toHex data))]
  | .bits data => .dict #[("bits", .list (data.map toPy))]
  | .seq elements => .dict #[("seq", .list (pyOfValues elements #[]))]
  | .union selector data => .dict #[("union", .list #[.int selector, pyOfValue data])]

/-- The tagged values so far, then those of the values, in order.

The loop runs in constant stack for any number of values. -/
def pyOfValues : List Value → Array PyValue → Array PyValue
  | [], out => out
  | value :: rest, out => pyOfValues rest (out.push (pyOfValue value))

end

/-- Decode a Python value. -/
def readValue {α : Type} (what : String) (value : PyValue) (decode : PyValue → Except String α) :
    Result α :=
  toResult what ((decode value).mapError UnreadArgument.mk)

/-- An error of SSZ reaches Python with its code, and its message names the error. -/
instance : ExportError Err where
  code := Err.code
  message := reprStr

/-- The type that a Python value in its tagged form names, if SSZ allows it.

A type from outside is checked once here, since the codec does not check it at every step. -/
def readType (type : PyValue) : Result Desc := do
  let shape ← readValue "type" type (descOf MAX_NESTING)
  toResult "type rejected" shape.wellFormed
  return shape

/-- The SSZ bytes of a value of a type. -/
def serializeOf (args : PyValue × PyValue) : Result ByteArray := do
  let (type, value) := args
  let shape ← readType type
  let value ← readValue "value" value (valueOf MAX_NESTING)
  toResult "value rejected" (serialize shape value)

/-- The SSZ bytes of a value of a type, both given in their tagged form. -/
@[export eth_ssz_serialize]
def serializeExport (args : PyValue) : Result PyValue := pyExport serializeOf args

/-- The value that SSZ bytes hold for a type, in its tagged form. -/
def deserializeOf (args : PyValue × ByteArray) : Result PyValue := do
  let (type, data) := args
  let shape ← readType type
  let value ← toResult "input rejected" (deserialize shape data)
  return pyOfValue value

/-- The value that SSZ bytes hold for a type given in its tagged form, as a tagged `dict`. -/
@[export eth_ssz_deserialize]
def deserializeExport (args : PyValue) : Result PyValue := pyExport deserializeOf args

/-- The 32-byte hash tree root of a value of a type. -/
def hashTreeRootOf (args : PyValue × PyValue) : Result ByteArray := do
  let (type, value) := args
  let shape ← readType type
  let value ← readValue "value" value (valueOf MAX_NESTING)
  toResult "value rejected" (hashTreeRoot shape value)

/-- The 32-byte hash tree root of a value of a type, both given in their tagged form. -/
@[export eth_ssz_hash_tree_root]
def hashTreeRootExport (args : PyValue) : Result PyValue := pyExport hashTreeRootOf args

/-- The step that one part of a path names, read against the type the path has reached.

A part is a position, a word for a mixed-in node, or the name of a field of a container.

A container takes the names of its fields only; a position given for a field is refused. -/
def pathStep (shape : Option Desc) (part : PyValue) : Result PathStep :=
  match part, shape with
  | .int position, some (.container _ _) | .int position, some (.progressiveContainer _ _ _) =>
    toResult "path rejected" (.error (Err.noSuchField position) : Except Err PathStep)
  | .int position, _ => return .position position
  -- The word `__len__` names the length.
  | .str "__len__", _ => return .length
  -- The word `__active_fields__` names the field layout of a progressive container.
  | .str "__active_fields__", _ => return .activeFields
  -- The word `__selector__` names the selector of a union.
  | .str "__selector__", _ => return .selector
  | .str name, some (.container names _) | .str name, some (.progressiveContainer _ names _) =>
    if names.contains name then return .position (names.idxOf name)
    -- A field that the struct does not declare; a name has no position, so the fault carries 0.
    else toResult "path rejected" (.error (Err.noSuchField 0) : Except Err PathStep)
  -- A name on a basic value, which has no parts to address.
  | .str _, some .bool | .str _, some (.uint _) =>
    toResult "path rejected" (.error Err.noParts : Except Err PathStep)
  -- A name on another shape: a position spelled as something other than an integer.
  | .str _, some _ => toResult "path rejected" (.error Err.notAPosition : Except Err PathStep)
  | .str name, none => rejectArgument "path" s!"no field {name}"
  | _, _ => rejectArgument "path" "a part must be an int or a str"

/-- The steps that the parts of a path name, in path order, after the steps read (held last first).

The type is the one those steps reach, or none where they leave the tree.

The first part past that point gets the fault that the index gives for any step there. -/
def pathSteps (root : Desc) (read : List PathStep) (shape : Option Desc) :
    List PyValue → Result (List PathStep)
  | [] => return read.reverse
  | part :: rest => do
    -- No step resolves past the point where the steps leave the tree, so reading stops there.
    if shape.isNone then
      let _ ← toResult "path rejected" (getGeneralizedIndex root (read.reverse ++ [.position 0]))
    let step ← pathStep shape part
    let next := shape.bind fun shape => (shape.resolveStep step).toOption.bind (·.2)
    pathSteps root (step :: read) next rest

/-- The generalized index of the node that a path selects in the tree of a type. -/
def generalizedIndexOf (args : PyValue × List PyValue) : Result Nat := do
  let (type, path) := args
  let shape ← readType type
  toResult "path rejected" (getGeneralizedIndex shape (← pathSteps shape [] (some shape) path))

/-- The generalized index of the node that a path selects in the tree of a type.

The type is in its tagged form.

Each part of the path is a position, a field name, or a word for a mixed-in node.

A field of a container is named, never given by its position. -/
@[export eth_ssz_generalized_index]
def generalizedIndexExport (args : PyValue) : Result PyValue := pyExport generalizedIndexOf args

/-- The branch that proves the node at a generalized index of a value against its root.

The value is first checked by serializing it, so a value that does not fit gets no proof. -/
def merkleProofOf (args : PyValue × PyValue × Nat) : Result (List ByteArray) := do
  let (type, value, gindex) := args
  let shape ← readType type
  let value ← readValue "value" value (valueOf MAX_NESTING)
  let _ ← toResult "value rejected" (serialize shape value)
  toResult "proof rejected" (buildProof shape value gindex)

/-- The branch that proves the node at a generalized index of a value against its root.

The type and the value are in their tagged form.

The branch lists the sibling of each node on the path, from the node up to the root.

The root itself has no branch, so index 1 is refused. -/
@[export eth_ssz_merkle_proof]
def merkleProofExport (args : PyValue) : Result PyValue := pyExport merkleProofOf args

/-- The root of 32-byte chunks, in a tree padded to a power of two.

The width is the limit if one is given, and the number of chunks otherwise. -/
def merkleizeChunksOf (args : List ByteArray × Option Nat) : Result ByteArray := do
  let (chunks, limit) := args
  toResult "chunks rejected" (checkChunks chunks)
  toResult "chunks rejected" (merkleizeBoundedUnchecked chunks.toArray limit)

/-- The root of 32-byte chunks, in a tree padded to a power of two.

The width is the limit if one is given, and the number of chunks otherwise.

A limit below the number of chunks is refused, and so is a chunk of another width. -/
@[export eth_ssz_merkleize_chunks]
def merkleizeChunksExport (args : PyValue) : Result PyValue := pyExport merkleizeChunksOf args

/-- Whether one leaf and its branch rebuild a root, at a generalized index. -/
def verifyMerkleProofOf (args : ByteArray × List ByteArray × Nat × ByteArray) : Result Bool := do
  let (leaf, branch, index, root) := args
  toResult "proof rejected" (verifyMerkleProof leaf branch index root)

/-- Whether one leaf and its branch rebuild a root, at a generalized index.

The branch lists the sibling of each node on the path, from the leaf up.

A malformed request, such as index 1 or a node of another width than 32 bytes, is refused. -/
@[export eth_ssz_verify_merkle_proof]
def verifyMerkleProofExport (args : PyValue) : Result PyValue := pyExport verifyMerkleProofOf args

/-- The nodes that prove several generalized indices of a value at once. -/
def merkleMultiproofOf (args : PyValue × PyValue × List Nat) : Result (List ByteArray) := do
  let (type, value, indices) := args
  let shape ← readType type
  let value ← readValue "value" value (valueOf MAX_NESTING)
  let _ ← toResult "value rejected" (serialize shape value)
  toResult "proof rejected" (buildMultiproof shape value indices)

/-- The nodes that prove several generalized indices of a value at once.

The type and the value are in their tagged form.

The nodes are those of the helper indices, in descending order of index. -/
@[export eth_ssz_merkle_multiproof]
def merkleMultiproofExport (args : PyValue) : Result PyValue := pyExport merkleMultiproofOf args

/-- Whether several leaves and the nodes they need rebuild a root. -/
def verifyMerkleMultiproofOf (args : List ByteArray × List ByteArray × List Nat × ByteArray) :
    Result Bool := do
  let (leaves, proof, indices, root) := args
  toResult "proof rejected" (verifyMerkleMultiproof leaves proof indices root)

/-- Whether several leaves and the nodes they need rebuild a root.

There is one leaf for each index, and one node for each helper index, in descending order.

A malformed request, such as no index, a repeated index or an index below another, is refused. -/
@[export eth_ssz_verify_merkle_multiproof]
def verifyMerkleMultiproofExport (args : PyValue) : Result PyValue :=
  pyExport verifyMerkleMultiproofOf args

/-- The value in its tagged form that a JSON document writes, for a type in its tagged form. -/
def valueOfJsonOf (args : PyValue × PyValue) : Result PyValue := do
  let (type, document) := args
  let shape ← readType type
  let value ← toResult "document rejected"
    (EthLib.Serialization.Ssz.valueOf shape (spellingOf MAX_NESTING type) document.toJson)
  return pyOfValue value

/-- The value in its tagged form that a JSON document writes, under the JSON mapping of SSZ.

The type is in its tagged form, where `{"byte": None}` is the byte alias of `{"uint": 1}`.

The document is the parsed JSON: a `dict`, a `list`, a `str`, an `int`, a `bool` or `None`. -/
@[export eth_ssz_value_of_json]
def valueOfJsonExport (args : PyValue) : Result PyValue := pyExport valueOfJsonOf args

/-- The JSON document of a value, under the JSON mapping of SSZ. -/
def jsonOfValueOf (args : PyValue × PyValue) : Result PyValue := do
  let (type, value) := args
  let shape ← readType type
  let value ← readValue "value" value (valueOf MAX_NESTING)
  let _ ← toResult "value rejected" (serialize shape value)
  let document ← toResult "value rejected"
    (EthLib.Serialization.Ssz.jsonOf shape (spellingOf MAX_NESTING type) value)
  return PyValue.ofJson document

/-- The JSON document of a value, under the JSON mapping of SSZ, parsed.

The type and the value are in their tagged form, and the type may spell the byte alias. -/
@[export eth_ssz_json_of_value]
def jsonOfValueExport (args : PyValue) : Result PyValue := pyExport jsonOfValueOf args

end EthLib.Serialization.Ssz.Exports
