module

public import EthLib.Execution.Trie.Range
public import Std.Data.TreeMap.Basic

/-!
# `Trie.Witness`

Read and update a trie from a set of node preimages.

Source: EIP-8025, "Optional Execution Proofs", section "Stateless input and output".

The witness is the `state` list of its `ExecutionWitness` container.
-/

@[expose] public section

namespace EthLib.Execution.Trie

open EthLib.Base
open EthLib.Serialization.Rlp

/-- Why a witness check fails. -/
inductive WitnessError where
  | proof (error : ProofError)
  | rlp (error : RlpError)

/-- The stable code of a witness error; an RLP error reports `TrieError.rlp`. -/
def WitnessError.code : WitnessError → UInt32
  | .proof error => error.code
  | .rlp error => (TrieError.rlp error).code

/-- The form of a witness error names the proof error, or `TrieError.rlp` for an RLP error. -/
def WitnessError.reprPrec : WitnessError → Nat → Std.Format
  | .proof error, _ => repr error
  | .rlp error, _ => repr (TrieError.rlp error)

instance : Repr WitnessError := ⟨WitnessError.reprPrec⟩

/-- A child is held by the parent, or is a node that has not been encoded. -/
inductive Child where
  /-- A node reference held by its parent. -/
  | held (reference : Item)
  /-- A decoded node that has not yet been encoded. -/
  | node (node : InternalNode)

deriving instance DecidableEq for InternalNode
deriving instance DecidableEq for Child

/-- The child left after consuming part or all of an extension. -/
def extensionTail (rest : List Nibble) (ref : Item) : Child :=
  if rest.isEmpty then .held ref else .node (.extension rest ref)

/-- The branch view of an empty node. -/
def emptyBranchView : Vector (Option Child) 16 × ByteArray :=
  (Vector.replicate 16 none, .empty)

/-- View a leaf, extension or branch as sixteen children and one value. -/
def branchView : InternalNode → Except WitnessError (Vector (Option Child) 16 × ByteArray)
  | .leaf rest value =>
    match rest with
    -- A leaf with no rest stores its value at this path.
    | [] => .ok (Vector.replicate 16 none, value)
    -- A leaf with a rest stores its remaining leaf below the first nibble.
    | nibble :: rest =>
      .ok ((Vector.replicate 16 none).set nibble (some (.node (.leaf rest value))), .empty)
  | .extension segment subnode =>
    match segment with
    -- An extension must consume at least one nibble.
    | [] => .error (.proof .emptyExtension)
    -- The child is held as a node until a later step needs its encoding.
    | nibble :: rest =>
      .ok ((Vector.replicate 16 none).set nibble (some (extensionTail rest subnode)), .empty)
  | .branch subnodes value =>
    -- A branch already gives its sixteen held children and its value.
    .ok (Vector.ofFn fun nibble =>
      let item := subnodes[nibble]
      if item == .bytes .empty then none else some (Child.held item), value)

/-- Encode a child as the item that its parent holds. -/
def encodeChild (hash : ByteArray → Hash32) : Child → Except WitnessError Item
  -- A held child already has the item that its parent uses.
  | .held reference => .ok reference
  -- A new child is encoded with the trie threshold of 32 bytes.
  | .node node => (encodeInternalNode hash (some node)).mapError .rlp

/-- Encode sixteen children as the items of a branch. -/
def encodeChildren (hash : ByteArray → Hash32) (children : Vector (Option Child) 16) :
    Except WitnessError (Vector Item 16) := do
  mapMVector (fun nibble =>
    match children[nibble] with
    | none => pure (.bytes .empty)
    | some child => encodeChild hash child) (List.finRange 16)

/-- The first encoding of each hash in the witness. -/
def witnessIndex (nodes : List (Hash32 × ByteArray)) : Std.TreeMap Hash32 ByteArray :=
  -- Inserting from right to left leaves the first entry for each digest.
  nodes.foldr (fun entry index => index.insert entry.1 entry.2) ∅

/-- Resolve a hash through the index and leave embedded nodes in their parent. -/
def lookupIndexed (index : Std.TreeMap Hash32 ByteArray) (reference : Item) :
    Except ProofError Item :=
  match reference with
  | .list _ => .ok reference
  | .bytes digest =>
    if size : digest.size = 32 then
      match index[(⟨digest.data, size⟩ : Hash32)]? with
      | some encoded => (decode encoded).mapError .rlp
      | none => .error (.missingNode (some digest))
    else lookupNode [] reference

/-- Resolve an embedded child or a reference to a witness node. -/
abbrev WitnessLookup := Item → Except ProofError Item

/-- Read a held child and decode its node, or return no node for an empty reference. -/
def readChildWith (resolve : WitnessLookup) (child : Child) :
    Except WitnessError (Option InternalNode) := do
  match child with
  -- A new child is already decoded and needs no witness node.
  | .node node => return some node
  -- A held child is looked up only when its shape is needed.
  | .held reference =>
    let item ← resolve reference |>.mapError .proof
    match item with
    -- An empty reference is no node.
    | .bytes data =>
      if data.size = 0 then return none
      else throw (.proof .invalidNode)
    -- A non-empty node must have one of the three trie node shapes.
    | .list _ => return (← decodeNode item |>.mapError .proof)

/-- Read a held node as a branch view. -/
def childBranchViewWith (resolve : WitnessLookup) (child : Child) :
    Except WitnessError (Vector (Option Child) 16 × ByteArray) := do
  match ← readChildWith resolve child with
  | some node => branchView node
  | none => return emptyBranchView

/-- Put a nonempty segment back in front of the rebuilt child. -/
def prependPath (hash : ByteArray → Hash32) (segment : List Nibble) :
    Option Child → Except WitnessError (Option Child)
  | none => .ok none
  | some (.held ref) => .ok (some (.node (.extension segment ref)))
  | some (.node (.leaf path value)) => .ok (some (.node (.leaf (segment ++ path) value)))
  | some (.node (.extension path ref)) => .ok (some (.node (.extension (segment ++ path) ref)))
  | some (.node (.branch children value)) => do
    let ref ← encodeChild hash (.node (.branch children value))
    return some (.node (.extension segment ref))

/-- The normalized node for sixteen children and one value. -/
def normalizeWith (hash : ByteArray → Hash32) (resolve : WitnessLookup)
    (children : Vector (Option Child) 16) (value : ByteArray) :
    Except WitnessError (Option Child) := do
  let occupied := (List.finRange 16).filter fun nibble => children[nibble].isSome
  match occupied with
  -- No child leaves no node unless a value ends at this path.
  | [] =>
    if value.size = 0 then return none
    else return some (.node (.leaf [] value))
  -- A value keeps one child in a branch. Otherwise the child absorbs this nibble.
  | [nibble] =>
    if value.size ≠ 0 then
      return some (.node (.branch (← encodeChildren hash children) value))
    -- A sole surviving child is read only when normalization must absorb its nibble.
    let some child := children[nibble]
      | throw (.proof .invalidNode)
    match ← readChildWith resolve child with
    -- The child absorbs the nibble, and a branch child goes below a one-nibble extension.
    | some node => prependPath hash [nibble] (some (.node node))
    | none => throw (.proof .invalidNode)
  -- Two or more children always form a branch.
  | _ => return some (.node (.branch (← encodeChildren hash children) value))

/-- The paths after consuming the first `d` nibbles. -/
def strip (d : Nat) (entries : List (List Nibble × ByteArray)) :=
  entries.map fun entry => (entry.1.drop d, entry.2)

/-- The entries left after replacing old paths and removing deletions. -/
def liveEntries (old writes : List (List Nibble × ByteArray)) :=
  ((old.filter fun e => !writes.any fun w => w.1 == e.1) ++ writes).filter
    fun e => e.2.size != 0

/-- The length of the extension segment that every write follows. -/
def extensionRun (segment : List Nibble) (writes : List (List Nibble × ByteArray)) :=
  writes.foldl (fun n e => min n (commonPrefixLength segment e.1)) segment.length

/-- Rebuild the written slots of a branch view, then keep or normalize the parent. -/
def rebuildBranchWith (hash : ByteArray → Hash32) (resolve : WitnessLookup)
    (recurse : Child → List (List Nibble × ByteArray) → Except WitnessError (Option Child))
    (child : Child) (writes : List (List Nibble × ByteArray)) :
    Except WitnessError (Option Child) := do
  let (oldChildren, oldValue) ← childBranchViewWith resolve child
  let newChildren ← mapMVector (fun nibble => do
    let below := writes.filter fun entry => entry.1.head? == some nibble
    if below.isEmpty then return oldChildren[nibble]
    let original := oldChildren[nibble].getD (.held (.bytes .empty))
    recurse original (strip 1 below)) (List.finRange 16)
  let newValue := match writes.find? fun entry => entry.1 == [] with
    | some (_, value) => value
    | none => oldValue
  if decide (oldValue = newValue) && decide (oldChildren.toArray = newChildren.toArray) then
    return some child
  normalizeWith hash resolve newChildren newValue

/-- Build the subtree from the surviving entries when the old subtree is empty or one leaf. -/
def rebuildSmall (hash : ByteArray → Hash32) (old writes : List (List Nibble × ByteArray)) :
    Except WitnessError (Option Child) :=
  ((patricialize hash (liveEntries old writes) 0).map (·.map Child.node)).mapError .rlp

/-- Rebuild a child from writes whose paths start at that child. -/
def rebuildWith (hash : ByteArray → Hash32) (resolve : WitnessLookup)
    (fuel : Nat) (child : Child) (writes : List (List Nibble × ByteArray)) :
    Except WitnessError (Option Child) :=
  match fuel with
  | 0 => .error (.proof (.missingNode none))
  | fuel + 1 =>
    if writes.isEmpty then .ok (some child)
    else
      let branch := fun _ : Unit => rebuildBranchWith hash resolve
        (rebuildWith hash resolve fuel) child writes
      match child with
      | .held (.bytes data) => if data.size = 0 then rebuildSmall hash [] writes else branch ()
      | .node (.leaf path value) => rebuildSmall hash [(path, value)] writes
      | .node (.extension segment ref) =>
        match extensionRun segment writes with
        | 0 => branch ()
        | n + 1 => do
          let rest := extensionTail (segment.drop (n + 1)) ref
          let result ← rebuildWith hash resolve (fuel - n) rest (strip (n + 1) writes)
          prependPath hash (segment.take (n + 1)) result
      | _ => branch ()
termination_by fuel
decreasing_by all_goals omega

/-- The list model of `readChildWith`. -/
abbrev readChild (nodes : List (Hash32 × ByteArray)) :=
  readChildWith (lookupNode nodes)

/-- The list model of `childBranchViewWith`. -/
abbrev childBranchView (nodes : List (Hash32 × ByteArray)) :=
  childBranchViewWith (lookupNode nodes)

/-- The list model of `normalizeWith`. -/
abbrev normalize (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray)) :=
  normalizeWith hash (lookupNode nodes)

/-- The list model of `rebuildBranchWith`. -/
abbrev rebuildBranch (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray)) :=
  rebuildBranchWith hash (lookupNode nodes)

/-- The list model of `rebuildWith`. -/
abbrev rebuild (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray)) :=
  rebuildWith hash (lookupNode nodes)

/-- Keep the last write of each key, including a final empty value. -/
def lastWrites : List (ByteArray × ByteArray) → List (ByteArray × ByteArray)
  | [] => []
  | (key, value) :: rest =>
    -- A key is kept only at its last write, including when that write removes it.
    if rest.any fun entry => sameBytes entry.1 key then lastWrites rest
    else (key, value) :: lastWrites rest

/-- The nodes indexed by their hashes, with the empty root inserted when needed. -/
def readSet (hash : ByteArray → Hash32) (root : Hash32) (nodes : List ByteArray) :
    List (Hash32 × ByteArray) :=
  -- The empty root has no sent node, so its 0x80 encoding is the first lookup.
  let nodes := if root = emptyTrieRoot hash then ⟨#[0x80]⟩ :: nodes else nodes
  nodes.map fun encoded => (hash encoded, encoded)

/-- The recursive walk over one witness node. -/
def witnessWalkWith (resolve : WitnessLookup) :
    Nat → Item → List Nibble → Except WitnessError (Option ByteArray)
  | 0, _, _ => .error (.proof (.missingNode none))
  | fuel + 1, item, path =>
    match item with
    | .bytes data =>
      if data.size = 0 then .ok none else .error (.proof .invalidNode)
    | .list _ => do
      -- Each node is decoded only after the path reaches its encoding.
      match ← decodeNode item |>.mapError .proof with
      | .leaf rest value =>
        -- A leaf returns its value only when its stored rest equals the path.
        return if rest = path then some value else none
      | .extension segment subnode =>
        -- The path follows an extension only when its whole segment matches.
        if segment = path.take segment.length then
          -- A child held by a hash is looked up before the next step.
          let child ← resolve subnode |>.mapError .proof
          -- The consumed segment is removed before the child walk.
          witnessWalkWith resolve fuel child (path.drop segment.length)
        else
          -- A nonmatching extension leaves the path outside the trie.
          return none
      | .branch subnodes value =>
        match path with
        | [] =>
          -- An empty remaining path returns the branch value when it is set.
          return if value.size = 0 then none else some value
        | nibble :: rest =>
          -- A branch follows the child selected by the next path nibble.
          let child ← resolve subnodes[nibble] |>.mapError .proof
          witnessWalkWith resolve fuel child rest

/-- The list model of `witnessWalkWith`. -/
abbrev witnessWalk (nodes : List (Hash32 × ByteArray)) :=
  witnessWalkWith (lookupNode nodes)

/-- The value of a key in the trie of `root`, read from witness nodes. -/
def witnessGet (hash : ByteArray → Hash32) (root : Hash32) (secured : Bool)
    (nodes : List ByteArray) (key : ByteArray) : Except WitnessError (Option ByteArray) := do
  -- The path is the key, or the hash of the key, written as nibbles.
  let path := keyPath hash secured key
  let resolve := lookupIndexed (witnessIndex (readSet hash root nodes))
  -- The root reference is read from the witness set.
  let rootNode ← resolve (.bytes ⟨root.toArray⟩) |>.mapError .proof
  witnessWalkWith resolve (path.length + 1) rootNode path

/-- The root after a batch of writes, read from witness nodes. -/
def witnessUpdate (hash : ByteArray → Hash32) (root : Hash32) (secured : Bool)
    (nodes : List ByteArray) (writes : List (ByteArray × ByteArray)) :
    Except WitnessError Hash32 := do
  -- Last-write reduction keeps delete paths while removing repeated keys.
  let writes := lastWrites writes
  -- The rebuild object stores each key as its trie path.
  let object := writes.map fun (key, value) => (keyPath hash secured key, value)
  let resolve := lookupIndexed (witnessIndex (readSet hash root nodes))
  let child := Child.held (.bytes ⟨root.toArray⟩)
  -- One more level than the longest write path is enough for the rebuild.
  match ← rebuildWith hash resolve (longestPath object + 1) child object with
  | none => return emptyTrieRoot hash
  -- A held result is the unchanged root reference.
  | some (.held _) => return root
  | some (.node node) => (encode (unencoded (some node))).map hash |>.mapError .rlp

end EthLib.Execution.Trie
