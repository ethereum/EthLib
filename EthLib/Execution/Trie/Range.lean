module

public import EthLib.Base.ListChain
public import EthLib.Execution.Trie.Proof

/-!
# `Trie.Range`

A range proof: consecutive keys of a trie, with the nodes on the paths of its two ends.

A client checks against a root alone that the range holds every key between its two ends.

That holds when the hash resists collisions, as Keccak-256 is assumed to.

The snap capability of devp2p sends such ranges, as [`execution/snap.md`][snap] says.

Its sections AccountRange (0x01) and StorageRanges (0x03) describe the proofs.

Those sections state what the proof shows, not how to check it.

The check below is EthLib's own algorithm.

[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md
-/

@[expose] public section

namespace EthLib.Execution.Trie

open EthLib.Base
open EthLib.Serialization.Rlp

/-- Why a range of a trie is rejected. -/
inductive RangeError where
  /-- The key at `index`, counted from 0, is not above the key before it. -/
  | unsorted (index : Nat)
  /-- The key at `index`, counted from 0, is below the starting key. -/
  | beforeStart (index : Nat)
  /-- The value at `index`, counted from 0, is the empty byte string, which the trie never stores.
  -/
  | emptyValue (index : Nat)
  /-- A node that the check needs is missing from the proof, or a node or reference is malformed. -/
  | proof (error : ProofError)
  /-- The RLP encoding of a node failed, because a payload has `2^64` bytes or more. -/
  | rlp (error : RlpError)
  /-- A branch on one of the two paths holds a value, but every key has 64 nibbles. -/
  | branchValue
  /-- The entries do not build the trie of the root that the proof shows. -/
  | mismatch
  deriving DecidableEq, ErrorRepr

/-- The stable code of an error, one per constructor.

The code ignores the arguments of the constructor, which the message carries.

The codes start at 201, above every code of a trie error and of a proof error.

A new constructor takes a new code, so that each code keeps its meaning. -/
def RangeError.code : RangeError → UInt32
  | .unsorted _ => 201
  | .beforeStart _ => 202
  | .emptyValue _ => 203
  | .proof _ => 204
  | .rlp _ => 205
  | .branchValue => 206
  | .mismatch => 207

/-- Where the keys of a subtree lie, against a range. -/
inductive RangePlace where
  /-- On the path of one end of the range: the subtree may hold keys on both sides of that end. -/
  | boundary
  /-- Every key of the subtree is below the first end of the range. -/
  | before
  /-- Every key of the subtree is inside the range. -/
  | inside
  /-- Every key of the subtree is above the last end of the range. -/
  | after
  deriving Repr, DecidableEq

/-- Where the keys whose paths start with `pre` lie, against the range from `left` to `right`.

No last end means that the range runs to the end of the trie.

A path that is no prefix of an end compares with every extension of itself as it does alone.

So it falls wholly before, inside or after the range. -/
def rangePlace (left : List Nibble) (right : Option (List Nibble)) (pre : List Nibble) :
    RangePlace :=
  -- A prefix of an end lies on the path of that end.
  if pre.isPrefixOf left || right.any pre.isPrefixOf then .boundary
  else if pre < left then .before
  else if right.any (· < pre) then .after
  else .inside

/-- The item that a reference points to, with the proof nodes indexed by their hashes.

- The empty byte string points to no node.
- A 32-byte string is the hash of a proof node, which is decoded.
- A list is a node held inside its parent.

Unlike a proof of one key, a range proof is a set of nodes, so the nodes come in any order. -/
def lookupNode (nodes : List (Hash32 × ByteArray)) (reference : Item) (isRoot : Bool := false) :
    Except ProofError Item :=
  match reference with
  -- `n(I, i) = c(I, i)` when `||RLP(c(I, i))|| < 32`: the node inside its parent, Appendix D.
  | .list _ => .ok reference
  | .bytes digest =>
    -- `n(∅, i) = ()`, no node.
    if digest.size = 0 then
      .ok reference
    -- `n(I, i) = KEC(RLP(c(I, i)))`: the proof node with that hash.
    else if digest.size = 32 then
      match nodes.find? fun (hash, _) => hash.toList == digest.data.toList with
      | some (_, encoded) =>
        -- `n` holds a node by hash only from 32 bytes on, and the root at any size.
        if isRoot || 32 ≤ encoded.size then (decode encoded).mapError .rlp
        else .error (.hashedNode encoded.size)
      | none => .error (.missingNode (some digest))
    else
      .error (.invalidReference digest.size)

/-- Check the subtree that `reference` holds at the path `pre`, against `entries`.

The entries are those whose paths start with `pre`, as full paths with their values.

It returns whether the subtree holds a key after the range. -/
def checkSubtree (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray))
    (left : List Nibble) (right : Option (List Nibble)) :
    Nat → Item → List Nibble → List (List Nibble × ByteArray) → Except RangeError Bool
  -- Why fuel: a call that goes deeper has a path that is a prefix of an end.
  --
  -- The range check passes two ends of 64 nibbles, as long as `left`.
  --
  -- Each such call is at least one nibble deeper than its caller.
  --
  -- So at most one more than the length of `left` such calls nest.
  --
  -- One last call then leaves the paths.
  --
  -- So with ends of one length, a budget of two more than that length never runs out.
  --
  -- The budget never runs out, so this error never occurs.
  | 0, _, _, _ => .error (.proof (.missingNode none))
  | fuel + 1, reference, pre, entries =>
    match rangePlace left right pre with
    -- Each subtree before the first end must hold no entry.
    | .before => if entries.isEmpty then .ok false else .error .mismatch
    -- Each subtree after the last end must hold no entry, too.
    --
    -- Any node after the range holds a key there, as the proof shows.
    | .after => if entries.isEmpty then .ok (reference != .bytes .empty) else .error .mismatch
    -- Each subtree between the two paths must be the subtree that the entries under it build.
    --
    -- The parent must hold the node that the entries build, as the parent of a trie does.
    --
    -- So the check needs no node off the two paths.
    --
    -- Their parents hold each such subtree by reference.
    | .inside => do
      let node ← (patricialize hash entries pre.length).mapError .rlp
      let held ← (encodeInternalNode hash node).mapError .rlp
      if held = reference then .ok false else .error .mismatch
    -- A node on the path of an end: held inside its parent, or a proof node found by its hash.
    | .boundary => do
      -- Only the root, at the empty path, is held by hash at any size.
      let item ← (lookupNode nodes reference (isRoot := pre.isEmpty)).mapError .proof
      if item = .bytes .empty then
        if entries.isEmpty then return false else throw .mismatch
      match ← (decodeNode item).mapError .proof with
      | .leaf restOfKey value =>
        let key := pre ++ restOfKey
        -- The empty value `()` sets no key, as in the check of a proof for one key.
        if value.size = 0 then
          if entries.isEmpty then return false else throw .mismatch
        if left ≤ key && right.all (key ≤ ·) then
          -- The key is inside the range, so it is the one entry here.
          if entries = [(key, value)] then return false else throw .mismatch
        else if entries.isEmpty then
          return right.any (· < key)
        else
          throw .mismatch
      | .extension keySegment subnode =>
        let deeper := pre ++ keySegment
        -- `c(I, j)`: the child of an extension is a branch, checked where the proof holds it.
        if rangePlace left right deeper = .boundary then
          let child ← (lookupNode nodes subnode).mapError .proof
          unless isBranchItem child do throw (.proof .extensionChild)
        -- Each entry below the extension goes on with its run of nibbles.
        unless entries.all fun (key, _) => deeper.isPrefixOf key do throw .mismatch
        -- Between the ends, the entries build the child, which must be a branch too.
        if rangePlace left right deeper = .inside then
          match ← (patricialize hash entries deeper.length).mapError .rlp with
          | some (.branch _ _) => pure ()
          | _ => throw (.proof .extensionChild)
        checkSubtree hash nodes left right fuel subnode deeper entries
      | .branch subnodes value =>
        -- Each key has 64 nibbles, so no key ends at a branch.
        --
        -- So a branch on the two paths holds no value.
        if value.size ≠ 0 then throw .branchValue
        -- Each entry goes on below the branch, to the child of its next nibble.
        unless entries.all fun (key, _) => pre.length < key.length do throw .mismatch
        let afterRange ← (List.finRange 16).mapM fun nibble =>
          checkSubtree hash nodes left right fuel subnodes[nibble] (pre ++ [nibble])
            (entries.filter fun (key, _) => key[pre.length]? = some nibble)
        return afterRange.any id

/-- Check a range of the trie of `root` from `start`, against its proof.

Each entry is a key and its value in the trie, whose keys are not hashed again.

It returns whether the trie holds a key after the last entry.

With no entry, the range runs from the start to the end of the trie.

The check then returns false, since the trie holds no key from the start on. -/
def verifyRange (hash : ByteArray → Hash32) (root start : Hash32)
    (entries : List (Hash32 × ByteArray)) (proof : List ByteArray) : Except RangeError Bool := do
  -- `y(I)` of Appendix D: each key, a 32-byte hash, as its path of 64 nibbles.
  let obj := entries.map fun (key, value) => (bytesToNibbleList ⟨key.toArray⟩, value)
  -- The first end is a starting key, which the trie may not hold.
  let left := bytesToNibbleList ⟨start.toArray⟩
  -- Each error names the first entry that breaks its rule, which exists when the rule fails.
  let keys := obj.map Prod.fst
  -- snap, AccountRange (0x01) and StorageRanges (0x03): the entries are consecutive.
  --
  -- EthLib reads that as strictly increasing hashes.
  if let some (place, _, _) := findChainBreak? (· < ·) keys then
    -- The error gives the place of the second key of the first pair out of order.
    throw (.unsorted (place + 1))
  -- No entry lies below the starting hash, where the range starts.
  if obj.any fun (key, _) => key < left then
    throw (.beforeStart (obj.findIdx fun (key, _) => key < left))
  -- EthLib's rule: no value is empty, since a value of a state or storage trie never is.
  let emptyIndex := obj.findIdx fun (_, value) => value.size = 0
  if obj.any fun (_, value) => value.size = 0 then throw (.emptyValue emptyIndex)
  -- With no proof, the entries must be the whole trie.
  if proof.isEmpty then
    -- The whole trie: the entries must build the root.
    let trie : Trie :=
      { secured := false, data := entries.map fun (key, value) => (⟨key.toArray⟩, value) }
    match Trie.root hash trie with
    | .ok built => if built = root then return false else throw .mismatch
    | .error (.rlp error) => throw (.rlp error)
    -- The values were checked above, so this error never occurs.
    | .error .emptyValue => throw (.emptyValue emptyIndex)
  -- With a proof: a walk from the root along the starting hash and the last entry.
  else
    -- The walk takes its nodes from the proof.
    --
    -- The proof may hold nodes that the check never reaches, and the check ignores them.
    --
    -- The two paths share their upper nodes, so a sender may list those nodes twice.
    --
    -- The check accepts a node listed twice.
    let nodes := proof.map fun encoded => (hash encoded, encoded)
    -- The last end is the last key of the range.
    checkSubtree hash nodes left (obj.getLast?.map Prod.fst) (left.length + 2)
      (.bytes ⟨root.toArray⟩) [] obj

end EthLib.Execution.Trie
