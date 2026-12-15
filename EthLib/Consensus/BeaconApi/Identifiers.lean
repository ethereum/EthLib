module

public import EthLib.Consensus.BeaconApi.Encoding
public import EthLib.Serialization.Ssz.Codec.HexBytes
public import EthLib.Consensus.ForkChoice.OptimisticSync

/-!
# `Consensus.BeaconApi.Identifiers`

The identifiers that name a state, a block, a validator or a builder in the Beacon API.

Each identifier is read from its text, and resolved against the store of the fork choice.

The finalized flag is read from the same store, and the optimistic flag from the optimistic store.

[`params/index.yaml`] defines the state and block identifiers.

[`validator.yaml`] defines the validator identifier.

From PQ a validator is also named by its leanXMSS key, as [the PQ validator ID text] adds.

[`types/primitive.yaml`] defines the two flags.

SOUNDNESS.md records how this module reads the points that the source leaves open.

[`params/index.yaml`]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/params/index.yaml
[`validator.yaml`]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/apis/beacon/states/validator.yaml
[the PQ validator ID text]: https://github.com/barnabasbusa/beacon-APIs/blob/e20171e840de95fe00df0964ade75c6da017d209/apis/beacon/states/validator.yaml
[`types/primitive.yaml`]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/types/primitive.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Serialization.Ssz Cryptography.Bls Cryptography.Xmss

/-- The name of a state in a path: a word, a slot, or the root of the state. -/
inductive StateId where
  /-- The state after the head of the fork choice. -/
  | head
  /-- The state after the block of slot 0 on the chain of the head. -/
  | genesis
  /-- The state after the block of the finalized checkpoint. -/
  | finalized
  /-- The state after the block of the justified checkpoint. -/
  | justified
  /-- The state after the block of a slot on the chain of the head. -/
  | slot (slot : Slot)
  /-- The state whose root is given. -/
  | root (root : Root)
  deriving DecidableEq, Repr

/-- The name of a block in a path: a word, a slot, or the root of the block. -/
inductive BlockId where
  /-- The head of the fork choice. -/
  | head
  /-- The block of slot 0 on the chain of the head. -/
  | genesis
  /-- The block of the finalized checkpoint. -/
  | finalized
  /-- The block of a slot on the chain of the head. -/
  | slot (slot : Slot)
  /-- The block whose root is given. -/
  | root (root : Root)
  deriving DecidableEq, Repr

/-- The name of an entry of a registry, of validators or of builders: its index, or a key. -/
inductive RegistryId where
  /-- The entry at an index of the registry. -/
  | index (index : UInt64)
  /-- Any 48-byte key: before PQ, the first entry whose BLS public key it is; from PQ, none. -/
  | pubkey (pubkey : BLSPubkey)
  /-- From PQ, the first entry of the registry whose leanXMSS public key is the given one. -/
  | xmssPubkey (pubkey : XMSSPubkey)
  deriving DecidableEq, Repr

/-- The name of a validator in a request: its index, or a public key. -/
abbrev ValidatorId := RegistryId

/-- The name of a builder in a request: its index, or a public key. -/
abbrev BuilderId := RegistryId

/-- The number below 2^64 that a text writes in plain decimal, or none. -/
def parseUInt64 (text : String) : Option UInt64 :=
  -- The source names a slot or an index without fixing its text.
  --
  -- EthLib's choice: plain decimal, with no sign and no leading zero.
  match readNat (.str text) with
  -- A slot and an index are 64-bit numbers.
  | .ok n => Base.Uint64.ofNat? n
  | .error _ => none

/-- The error of a text that names nothing, with code 400. -/
def invalidId (kind text : String) : ErrorMessage :=
  -- The source has the example Invalid state ID: current, and the other kinds follow it.
  { code := 400, message := s!"Invalid {kind} ID: {text}" }

/-- The state identifier that a text writes, or an error with code 400. -/
def parseStateId (text : String) : Except ErrorMessage StateId :=
  -- `params/index.yaml`: one of the words head, genesis, finalized and justified.
  if text = "head" then .ok .head
  else if text = "genesis" then .ok .genesis
  else if text = "finalized" then .ok .finalized
  else if text = "justified" then .ok .justified
  -- Else a slot.
  else match parseUInt64 text with
    | some slot => .ok (.slot slot)
    -- Else a state root: 32 bytes, hex encoded with the 0x prefix.
    | none => match parseHexBytes 32 text with
      | some root => .ok (.root root)
      -- Else an invalid state identifier: code 400.
      | none => .error (invalidId "state" text)

/-- The block identifier that a text writes, or an error with code 400. -/
def parseBlockId (text : String) : Except ErrorMessage BlockId :=
  -- `params/index.yaml`: one of the words head, genesis and finalized, with no justified block.
  if text = "head" then .ok .head
  else if text = "genesis" then .ok .genesis
  else if text = "finalized" then .ok .finalized
  -- Else a slot.
  else match parseUInt64 text with
    | some slot => .ok (.slot slot)
    -- Else a block root: 32 bytes, hex encoded with the 0x prefix.
    | none => match parseHexBytes 32 text with
      | some root => .ok (.root root)
      -- Else an invalid block identifier: code 400.
      | none => .error (invalidId "block" text)

/-- The registry identifier that a text writes at a fork, or an error with code 400.

The kind names the registry in the message of the error. -/
def parseRegistryId (kind : String) (fork : Base.Fork) (text : String) :
    Except ErrorMessage RegistryId :=
  -- The source: an index of the registry.
  match parseUInt64 text with
  | some index => .ok (.index index)
  -- Else a public key: any 48 bytes, hex encoded with the 0x prefix, at every fork.
  | none => match parseHexBytes 48 text with
    | some pubkey => .ok (.pubkey ⟨pubkey⟩)
    -- The PQ validator ID text: from PQ, also any leanXMSS key, hex encoded with the 0x prefix.
    | none => match if .pq ≤ fork then parseHexBytes XMSS_PUBKEY_SIZE text else none with
      | some key => .ok (.xmssPubkey ⟨key⟩)
      -- Else an invalid identifier: code 400.
      | none => .error (invalidId kind text)

/-- The validator identifier that a text writes at a fork, or an error with code 400. -/
def parseValidatorId (fork : Base.Fork) (text : String) : Except ErrorMessage ValidatorId :=
  parseRegistryId "validator" fork text

/-- The builder identifier that a text writes at a fork, or an error with code 400. -/
def parseBuilderId (fork : Base.Fork) (text : String) : Except ErrorMessage BuilderId :=
  parseRegistryId "builder" fork text

/-- The text of a state identifier, with lowercase hex. -/
def printStateId : StateId → String
  | .head => "head"
  | .genesis => "genesis"
  | .finalized => "finalized"
  | .justified => "justified"
  | .slot slot => toString slot.toNat
  | .root root => toHex ⟨root.toArray⟩

/-- The text of a block identifier, with lowercase hex. -/
def printBlockId : BlockId → String
  | .head => "head"
  | .genesis => "genesis"
  | .finalized => "finalized"
  | .slot slot => toString slot.toNat
  | .root root => toHex ⟨root.toArray⟩

/-- The text of a registry identifier, with lowercase hex. -/
def printRegistryId : RegistryId → String
  | .index index => toString index.toNat
  | .pubkey pubkey => toHex ⟨pubkey.bytes.toArray⟩
  | .xmssPubkey key => toHex ⟨key.bytes.toArray⟩

variable {preset : Preset} {fork : Base.Fork}

/-- The root of the head of the fork choice, or none when the head cannot be computed. -/
def headRoot (config : Config) (fork : Base.Fork) (store : Store preset) : Option Root :=
  -- The source: the canonical head in the node's view, here the head of the fork choice.
  (store.getHead config fork).toOption.map (·.root)

/-- The root of the block at a slot on the chain of a block, or none. -/
def blockAtSlot (fork : Base.Fork) (store : Store preset) (start : Root) (slot : Slot) :
    Option Root := do
  -- The latest ancestor of the block at or below the slot.
  let node ← (store.getAncestor fork ⟨start, .pending⟩ slot).toOption
  let block ← store.blocks[node.root]?
  -- It must be at the slot itself, so a slot with no block names none.
  if block.slot = slot then some node.root else none

/-- The root of the block that an identifier names in the store, or none. -/
def resolveBlockId (config : Config) (fork : Base.Fork) (store : Store preset) :
    BlockId → Option Root
  -- The canonical head in the node's view.
  | .head => headRoot config fork store
  -- EthLib's choice: the block of slot 0 on the chain of the head.
  | .genesis => (headRoot config fork store).bind fun head =>
    blockAtSlot fork store head GENESIS_SLOT
  -- The block of the finalized checkpoint, as the store records it.
  | .finalized => some store.finalizedCheckpoint.root
  -- EthLib's choice: the block at the slot on the chain of the head.
  | .slot slot => (headRoot config fork store).bind fun head => blockAtSlot fork store head slot
  -- A root names a block only when the store holds it.
  | .root root => if store.blocks.contains root then some root else none

/-- The root of the block whose state root field is the given root, the first in the order of roots.

The store checks that the state after each of its blocks has the root that the block gives. -/
def blockOfStateRoot (store : Store preset) (stateRoot : Root) : Option Root :=
  -- The first block, in the order of roots, whose state root field is the root.
  (store.blocks.toList.find? fun (_, block) => block.stateRoot = stateRoot).map (·.1)

/-- The root of a block and the state after it, with its fork, when the store holds that state. -/
def stateAfterBlock (store : Store preset) (root : Root) :
    Option (Root × ForkedBeaconState preset) :=
  store.blockStates[root]?.map (root, ·)

/-- The state that an identifier names, with its fork and the root of the block it follows.

The given fork is the one whose rules find the head and walk the chain.

The state keeps its own fork, which can version the answer. -/
def resolveStateId (config : Config) (fork : Base.Fork) (store : Store preset) :
    StateId → Option (Root × ForkedBeaconState preset)
  -- A word names the state after the block that the same block identifier names.
  | .head => (resolveBlockId config fork store .head).bind (stateAfterBlock store)
  | .genesis => (resolveBlockId config fork store .genesis).bind (stateAfterBlock store)
  -- EthLib's choice: the state after the checkpoint block, not the checkpoint state.
  | .finalized => (resolveBlockId config fork store .finalized).bind (stateAfterBlock store)
  -- EthLib's choice: the state after the block of the justified checkpoint, as for finalized.
  | .justified => stateAfterBlock store store.justifiedCheckpoint.root
  -- EthLib's choice: the state after the block at the slot, so a slot with no block names none.
  | .slot slot => (resolveBlockId config fork store (.slot slot)).bind (stateAfterBlock store)
  -- EthLib's choice: the state after the first block whose state root field is the root.
  --
  -- So the root of a state after empty slots names none.
  | .root root => (blockOfStateRoot store root).bind (stateAfterBlock store)

/-- The index of the entry that an identifier names in a registry at a fork, or none.

The two functions read the BLS key and the leanXMSS key of an entry. -/
def resolveRegistryId {α : Type} (fork : Base.Fork) (registry : Array α)
    (pubkey : α → BLSPubkey) (xmssPubkey : α → XMSSPubkey) : RegistryId → Option UInt64
  -- An index names an entry when it is below the size of the registry.
  | .index index => if index.toNat < registry.size then some index else none
  -- Before PQ, a public key names the first entry of the registry that holds it.
  --
  -- The source does not say which entry a key held twice names: the first, EthLib's choice.
  --
  -- The PQ validator ID text: from PQ, validators and builders hold 36-byte leanXMSS keys.
  --
  -- So a 48-byte key names no entry, also in the form of 12 zero bytes then a leanXMSS key.
  | .pubkey key =>
    if .pq ≤ fork then none else (registry.findIdx? (pubkey · == key)).map UInt64.ofNat
  -- From PQ, a leanXMSS key names the first entry of the registry that holds it.
  --
  -- Before PQ it names none: the reader gives no such identifier then.
  | .xmssPubkey key =>
    if .pq ≤ fork then (registry.findIdx? (xmssPubkey · == key)).map UInt64.ofNat else none

/-- The index of the validator that an identifier names in a state, or none. -/
def resolveValidatorId (state : BeaconState preset fork) : ValidatorId → Option ValidatorIndex :=
  resolveRegistryId fork state.validators.data (·.pubkey) (·.xmssPubkey)

/-- Whether a block is the block of the finalized checkpoint or one of its ancestors.

The source asks whether a response references the finalized history of the chain. -/
def isFinalizedRoot (fork : Base.Fork) (store : Store preset) (root : Root) : Bool :=
  match store.blocks[root]? with
  -- A block that the store does not hold is not reported finalized.
  | none => false
  | some block =>
    -- The ancestor of the finalized block at the slot of the block is the block itself.
    match store.getAncestor fork ⟨store.finalizedCheckpoint.root, .pending⟩ block.slot with
    | .ok node => node.root == root
    -- A block with no such ancestor is not reported finalized.
    | .error _ => false

/-- Whether a response resolved to a node of the fork choice references a payload not verified.

The node reads the payload of its block by the fork of that block, from the epoch of its slot. -/
def isNodeExecutionOptimistic (config : Config) (optimistic : OptimisticStore preset fork)
    (node : ForkChoiceNode) : Bool :=
  -- The source: true if the response references an unverified execution payload.
  --
  -- Whether the node is optimistic, by the fork of its block.
  match optimistic.isNodeOptimisticAtFork config node with
  | .ok answer => answer
  -- From Gloas, a payload that no known block names can be the one before the anchor.
  --
  -- That payload is trusted, so it is not in the set of optimistic payloads.
  --
  -- EthLib's choice: the payload of Fulu that the first block of Gloas builds on reads the same.
  | .error (.payloadNotVerified _) => false
  -- EthLib's choice: a node of a block that the store does not know reads its root.
  | .error _ => optimistic.isOptimistic node.root

/-- Whether a response that references a block references a payload not yet verified.

From Gloas the source resolves a request for a block, a header or a state to its pending node.

For a block from Gloas, that node reads the payload that the block builds on.

That payload is the one that the state of the block holds. -/
def isExecutionOptimistic (config : Config) (optimistic : OptimisticStore preset fork)
    (root : Root) : Bool :=
  isNodeExecutionOptimistic config optimistic ⟨root, .pending⟩

end EthLib.Consensus.BeaconApi
