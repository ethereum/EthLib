module

public import EthLib.Engine.GetPayload

/-!
# `Engine.Node`

An execution node that keeps what the Engine API tells it, from one call to the next.

Each method is a step: the node and the request give an answer and the next node.

Each step answers with the rule of its method, on a view of the node.

A step comment names the method or the routine whose step it follows.

Sources, at commit `074c220` of execution-apis:

- the [payload validation][validation] of Paris
- the method [`engine_newPayloadV1`][new] of Paris
- the method [`engine_forkchoiceUpdatedV1`][fcu] of Paris
- the method [`engine_getPayloadV1`][get] of Paris
- the method [`engine_getPayloadV3`][get3] of Cancun, whose bundle the builds keep
- the [payload building][building] of Paris, which the builds follow
- the method [`engine_forkchoiceUpdatedV4`][fcu4] of Amsterdam, whose custody set the node adopts

The custody set comes from the [Engine API extensions][eip8070] of EIP-8070, at commit `edba685`.

At that commit the EIP is in Last Call, so its text may still change.

[validation]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-validation
[new]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_newpayloadv1
[fcu]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_forkchoiceupdatedv1
[get]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_getpayloadv1
[get3]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/cancun.md#engine_getpayloadv3
[building]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-building
[fcu4]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_forkchoiceupdatedv4
[eip8070]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8070.md#engine-api-extensions
-/

@[expose] public section

namespace EthLib.Engine

open Lean (Json)
open EthLib.Base
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Execution.Blocks (Block BlockChain RecentBlock)
open EthLib.Execution.Transactions (Transaction)

/-- What a node knows of the validity of a block. -/
inductive Validity where
  -- The state after a valid block lets a payload on it run.
  /-- The block and its ancestors are valid, and this is the state after the block. -/
  | valid (post : Execution.State.State)
  /-- The block or one of its ancestors is invalid. -/
  | invalid
  -- `engine_newPayloadV1`, step 5: a payload off the canonical chain may stay unvalidated.
  /-- The block arrived off the head and has not run: the request is kept, to run it later. -/
  | accepted (version : Nat) (params : Json)

/-- Whether a validity is that of a valid block. -/
def Validity.isValid : Validity → Bool
  | .valid _ => true
  | _ => false

/-- Whether a validity is that of an accepted block, which has not run. -/
def Validity.isAccepted : Validity → Bool
  | .accepted _ _ => true
  | _ => false

/-- A block that a node knows: the block at its fork, its validity and its proof of work totals. -/
structure KnownBlock where
  -- The node keeps the body, so the receipts of a block can be found again by running it.
  /-- The block at its fork: its header, its ommers, its transactions and its withdrawals. -/
  full : (fork : Fork) × Block fork Transaction
  /-- For a block of proof of work, its total difficulty and its parent's; `none` otherwise. -/
  powTotalDifficulty : Option (Nat × Nat)
  /-- What the node knows of its validity. -/
  validity : Validity

/-- A known block as a recent block of a chain: its fork, its header and its ommers. -/
def KnownBlock.toRecentBlock (b : KnownBlock) : RecentBlock :=
  ⟨b.full.1, b.full.2.header, b.full.2.ommers⟩

/-- A known block as the forkchoice update reads it: its parent, validity, number and time. -/
def KnownBlock.toKnownPayload (b : KnownBlock) : KnownPayload :=
  ⟨b.toRecentBlock.header.parentHash, b.validity.isValid, b.toRecentBlock.header.number,
    b.toRecentBlock.header.timestamp.toNat, b.powTotalDifficulty⟩

/-- An execution node, as the Engine API sees it. -/
structure Node where
  /-- The configuration of the chain. -/
  config : ChainConfig
  /-- The configuration of the transition, with the terminal total difficulty. -/
  transition : TransitionConfiguration
  /-- The known blocks by hash. -/
  blocks : ByHash KnownBlock
  /-- The forkchoice state of the last update that applied a head. -/
  forkchoice : ForkchoiceState
  /-- The finalized block that the last such update named, unless that hash was zero. -/
  finalized : Option Hash32
  /-- The completed builds, by payload ID. -/
  builds : List (PayloadId × StoredPayload)
  -- `engine_forkchoiceUpdatedV4`, step 3.2: the node samples blob transactions with this set.
  --
  -- The 16 bytes are a bitarray of the 128 columns, whose bit order no source fixes.
  --
  -- The node keeps the bytes as they come and never reads a bit.
  /-- The custody columns that the node adopted last, or none if it has adopted none. -/
  custody : Option (Vector UInt8 16)

/-- Whether the header of a recent block commits to its ommers and to an empty body.

An empty body has no transaction and, from Shapella, no withdrawal. -/
def commitsToEmptyBody (b : RecentBlock) : Bool :=
  let withdrawals := if h : .shapella ≤ b.fork then some (b.header.withdrawalsRoot h) else none
  let ommers := (Serialization.Rlp.encode (Execution.Blocks.ommersItem b.ommers)).toOption
  (Execution.Blocks.transactionsRoot []).toOption == some b.header.transactionsRoot &&
    (Execution.Blocks.withdrawalsRootOf (fork := b.fork) fun _ => []).toOption ==
      some withdrawals &&
    ommers.map Cryptography.Hash.Keccak.keccak256 == some b.header.ommersHash

namespace Node

/-- A node that knows one block, valid with a state, as its head.

There is no node when the header has no hash, or commits to another body or other ommers.

There is none either when a total is below the difficulty. -/
def ofAnchor (config : ChainConfig) (transition : TransitionConfiguration) (anchor : RecentBlock)
    (post : Execution.State.State) (totalDifficulty : Nat) : Option Node := do
  let hash ← anchor.header.hash.toOption
  -- The node keeps the block with an empty body, so its header must commit to it and its ommers.
  unless commitsToEmptyBody anchor do none
  let block : Block anchor.fork Transaction := ⟨anchor.header, [], anchor.ommers, fun _ => []⟩
  -- A block of proof of work also needs its total difficulty, at least its difficulty.
  --
  -- The total of its parent is then its own total minus its difficulty.
  --
  -- From Paris on, the total is not read.
  let pow ← if anchor.fork < .paris then
      if anchor.header.difficulty ≤ totalDifficulty then
        some (some (totalDifficulty, totalDifficulty - anchor.header.difficulty))
      else none
    else some none
  -- The safe and finalized hashes are zero, and the node knows no finalized block.
  --
  -- It holds no block below the anchor.
  --
  -- So an update on a valid head that names one as safe or finalized gives `-38002`.
  --
  -- That answer is EthLib's choice in step 5 of `engine_forkchoiceUpdatedV1`.
  --
  -- It has adopted no custody columns yet.
  return { config, transition,
           blocks := (∅ : ByHash KnownBlock).insert hash ⟨⟨_, block⟩, pow, .valid post⟩,
           forkchoice := ⟨hash, ZERO_HASH, ZERO_HASH⟩, finalized := none, builds := [],
           custody := none }

/-- The tree of the known blocks, as the forkchoice update reads it. -/
def payloadTree (node : Node) : PayloadTree :=
  node.blocks.map fun _ b => b.toKnownPayload

/-- The builds, as the request for a payload reads them. -/
def payloadStore (node : Node) : PayloadStore :=
  fun id => node.builds.lookup id

/-- The state after a known valid block. -/
def validPostState (node : Node) (hash : Hash32) : Option Execution.State.State :=
  match node.blocks[hash]? with
  | some ⟨_, _, .valid post⟩ => some post
  | _ => none

/-- The total difficulty of a known block of proof of work, and 0 for any other block. -/
def totalDifficulty (node : Node) (hash : Hash32) : Nat :=
  ((node.blocks[hash]?).bind (·.powTotalDifficulty)).elim 0 (·.1)

/-- The known blocks of the chain that ends at a block, oldest first, at most 255 of them.

The block hashes that a block reads need only the last 255 blocks before it. -/
def recentTo (node : Node) (hash : Hash32) : List RecentBlock :=
  ((ancestors node.payloadTree 255 hash).filterMap fun h => (node.blocks[h]?).map
      (·.toRecentBlock)).reverse

/-- The chain that ends at a block, with a state after it. -/
def chainAt (node : Node) (hash : Hash32) (post : Execution.State.State) : BlockChain :=
  ⟨node.config, post, node.recentTo hash⟩

/-- The node that also knows a block; its entry replaces any earlier entry of that hash. -/
def recordBlock (node : Node) (hash : Hash32) (b : KnownBlock) : Node :=
  { node with blocks := node.blocks.insert hash b }

/-- The node after the execution of a payload on its parent. -/
def recordExecution (node : Node) (hash : Hash32) (block : (fork : Fork) × Block fork Transaction)
    (status : PayloadStatus) (imported : Option ImportedPayload) : Node :=
  match imported with
  -- Payload validation, step 3: a valid payload is known as valid, with the state after it.
  | some payload =>
    node.recordBlock hash
      { full := block, powTotalDifficulty := none, validity := .valid payload.postState }
  -- Step 3: a payload invalid in execution is known as invalid.
  --
  -- Step 2: so is a payload on a parent that fails the terminal block check.
  --
  -- A payload whose execution aborts stays unknown.
  | none => if status.status = .invalid then node.recordBlock hash ⟨block, none, .invalid⟩ else node

/-- The answer of the method to a payload run on its known valid parent, and the next node. -/
def executeOn (node : Node) (hash : Hash32) (block : (fork : Fork) × Block fork Transaction)
    (post : Execution.State.State) (version : Nat) (params : Json) :
    Except EngineError NewPayloadAnswer × Node :=
  let parent := block.2.header.parentHash
  -- The payload runs on the chain that ends at its parent, with the state after that parent.
  match newPayloadOnChain node.transition (node.totalDifficulty parent)
      (node.chainAt parent post) version params with
  | .error e => (.error e, node)
  -- The node then records the payload, unless its execution aborts.
  | .ok answer =>
    (.ok answer.toAnswer,
      node.recordExecution hash block answer.payloadStatus answer.imported)

/-- The answer to a payload that the node does not know as valid or invalid, by its parent. -/
def newPayloadOnParent (node : Node) (hash : Hash32)
    (block : (fork : Fork) × Block fork Transaction)
    (version : Nat) (params : Json) :
    Except EngineError NewPayloadAnswer × Node :=
  -- `engine_newPayloadV1`, step 6: `ACCEPTED`, with no latest valid hash.
  --
  -- The node keeps the payload as accepted, with its request, as step 5 allows.
  let accept : Except EngineError NewPayloadAnswer × Node :=
    (.ok
      { payloadStatus := { status := .accepted, latestValidHash := none }
        reason := none },
      node.recordBlock hash ⟨block, none, .accepted version params⟩)
  let parent := block.2.header.parentHash
  match node.blocks[parent]? with
  -- Step 4: a payload whose parent is the valid head runs on the chain of that parent.
  --
  -- A payload on another valid parent is accepted.
  | some ⟨_, _, .valid post⟩ =>
    if parent = node.forkchoice.headBlockHash then node.executeOn hash block post version params
    else accept
  -- So is a payload on an accepted parent.
  | some ⟨_, _, .accepted _ _⟩ => accept
  -- Payload validation, step 1: each ancestor must pass validation, as in EIP-3675 block validity.
  --
  -- So a payload whose parent is invalid is invalid too, and the node keeps it as invalid.
  --
  -- Step 3: its latest valid hash is the latest valid block of the chain of its parent.
  --
  -- That hash is zero when that block is of proof of work.
  | some ⟨_, _, .invalid⟩ =>
    (.ok
      { payloadStatus :=
          { status := .invalid, latestValidHash := latestValidHash node.payloadTree parent }
        reason := none },
      node.recordBlock hash ⟨block, none, .invalid⟩)
  -- Step 6 of the method: a payload whose parent is unknown lacks requisite data, so it is syncing.
  | none =>
    (.ok { payloadStatus := { status := .syncing, latestValidHash := none }, reason := none }, node)

/-- The step of `engine_newPayload`: the status of a payload, with its reason, and the next node.
-/
def newPayloadStep (node : Node) (version : Nat) (params : Json) :
    Except EngineError NewPayloadAnswer × Node :=
  -- The checks before execution run first, and a payload that fails them leaves the node as it was.
  --
  -- They read the other parameters of the request too, so they say nothing of the block alone.
  match checkNewPayload node.config version params with
  | .error e => (.error e, node)
  | .ok (.error rejected) =>
    (.ok { payloadStatus := rejected.payloadStatus, reason := some rejected.reason }, node)
  | .ok (.ok checked) =>
    let header := checked.block.header
    -- The checks give a block whose hash is the block hash of the payload, so this always holds.
    match header.hash with
    | .error _ =>
      (.ok { payloadStatus := { status := .syncing, latestValidHash := none }, reason := none },
        node)
    | .ok hash =>
      match node.blocks[hash]? with
      -- Payload validation, step 4: a payload that the node already knows gets that status again.
      --
      -- A known valid payload is valid, with its own hash as the latest valid hash.
      | some ⟨_, _, .valid _⟩ =>
        (.ok
          { payloadStatus := { status := .valid, latestValidHash := some hash }, reason := none },
          node)
      -- A known invalid payload is invalid, with the latest valid block of its chain.
      | some ⟨_, _, .invalid⟩ =>
          (.ok
            { payloadStatus :=
                { status := .invalid, latestValidHash := latestValidHash node.payloadTree hash }
              reason := none },
            node)
      -- Any other payload, even one that the node keeps as accepted, gets the answer of its parent.
      | _ => node.newPayloadOnParent hash ⟨checked.fork, checked.block⟩ version params

/-- The node after it validates the accepted blocks of the chain that ends at a block. -/
def validateChain (node : Node) : Nat → Hash32 → Node
  -- The fuel bounds the number of blocks, and the update gives the number of known blocks.
  | 0, _ => node
  | fuel + 1, hash =>
    match node.blocks[hash]? with
    | some ⟨block, _, .accepted version params⟩ =>
      -- The blocks run oldest first: the chain up to the parent is validated before the block.
      let node := node.validateChain fuel block.2.header.parentHash
      match node.blocks[block.2.header.parentHash]? with
      -- Payload validation, step 1: a block runs on its parent once that parent is valid.
      --
      -- A block whose run aborts stays accepted.
      | some ⟨_, _, .valid post⟩ => (node.executeOn hash block post version params).2
      -- Step 1: a block whose parent is then invalid is invalid too.
      | some ⟨_, _, .invalid⟩ => node.recordBlock hash ⟨block, none, .invalid⟩
      -- A block whose parent is not known as valid or invalid stays accepted.
      | _ => node
    | _ => node

/-- The node after an update validates the chain of the head that it names. -/
def validateHead (node : Node) (version : Nat) (params : Json) : Node :=
  match forkchoiceUpdatedParams version params with
  | .ok (state, _) => node.validateChain node.blocks.size state.headBlockHash
  -- Parameters that do not decode validate nothing.
  | .error _ => node

/-- Whether an update names a head that the node knows as accepted, which it could not validate. -/
def headAccepted (node : Node) (version : Nat) (params : Json) : Bool :=
  match forkchoiceUpdatedParams version params with
  | .ok (state, _) => (node.blocks[state.headBlockHash]?).any (·.validity.isAccepted)
  | .error _ => false

/-- The node after an update applies a forkchoice state. -/
def applyForkchoice (node : Node) (state : ForkchoiceState) : Node :=
  { node with
    -- `engine_forkchoiceUpdatedV1`, step 7: the state becomes that of the node.
    forkchoice := state
    -- A finalized hash that is not zero becomes the known finalized block.
    finalized := if state.finalizedBlockHash = ZERO_HASH then node.finalized
      else some state.finalizedBlockHash }

/-- The forkchoice state that an update applies, if it applies its head. -/
def appliedForkchoiceState (node : Node) (version : Nat) (params : Json) : Option ForkchoiceState :=
  match forkchoiceUpdatedParams version params with
  | .ok (state, _) =>
    match Engine.forkchoiceUpdated node.transition node.payloadTree node.finalized state with
    | .ok { head := some _, .. } => some state
    | _ => none
  | .error _ => none

/-- An update on a node whose head is validated: the response, and the next node. -/
def forkchoiceUpdatedOnValidatedHead (node : Node) (version : Nat) (params : Json) :
    Except EngineError ForkchoiceUpdatedResponse × Node :=
  -- The response is that of the method on the tree of the known blocks and the finalized block.
  let answer := forkchoiceUpdatedCall node.config node.transition version
      node.payloadTree node.finalized
    params
  -- `engine_forkchoiceUpdatedV1`, step 7: the node applies the state whenever it applies the head.
  --
  -- Step 8: it keeps that state even when the checks of the payload attributes then fail.
  --
  -- Step 6 lets a node refuse a too deep reorganization with `-38006`, and this node never does.
  --
  -- It keeps the state after every valid block, so it takes a reorganization of any depth.
  let next := match node.appliedForkchoiceState version params with
    | some state => node.applyForkchoice state
    | none => node
  (forkchoiceUpdatedResponse <$> answer, next)

/-- The update of `engine_forkchoiceUpdated`, before any build: the response, and the next node. -/
def forkchoiceUpdatedStep (node : Node) (version : Nat) (params : Json) :
    Except EngineError ForkchoiceUpdatedResponse × Node :=
  -- `engine_forkchoiceUpdatedV1`, step 4: the head must be valid before the state is updated.
  --
  -- So the node first validates the accepted blocks of the chain of the head, oldest first.
  let node := node.validateHead version params
  -- Step 9: a head that is still accepted, since a run aborted, is syncing.
  --
  -- Step 4: the update then applies nothing.
  if node.headAccepted version params then
    (.ok
      { payloadStatus := { status := .syncing, latestValidHash := none }
        payloadId := none }, node)
  -- Otherwise the update runs on the validated node.
  else node.forkchoiceUpdatedOnValidatedHead version params

/-- The builder gives the choices, including the blobs bundle, and the transactions of a build.

The transactions are in the form of an execution payload.

Payload building leaves the transactions and the choices of a build to the node. -/
abbrev Builder := (Σ fork, PayloadAttributes fork) → BuildChoices × List ByteArray

/-- The builder with the choices of another, an empty blobs bundle and no transaction. -/
def Builder.empty (builder : Builder) : Builder :=
  fun attributes =>
    ({ (builder attributes).1 with bundle := { blobs := [], commitments := [], proofs := [] } }, [])

/-- Store the build of a fresh ID: with the builder's transactions, else with no transaction.

A build already held under the ID stays, and the node is unchanged when no build succeeds. -/
def storeBuild (node : Node) (builder : Builder) (version : Nat) (params : Json)
    (id : PayloadId) : Node :=
  -- Payload building, step 6: a node that already holds a build under that ID keeps it.
  if (node.builds.lookup id).isSome then node
  else match forkchoiceUpdatedParams version params with
    -- Otherwise the attributes of the request, as the version decodes them, build on the head.
    --
    -- The head is the head of the request, which the update applied, with the state after it.
    | .ok (state, some j) =>
      match payloadAttributesOfVersion version j, node.validPostState state.headBlockHash with
      | .ok decoded, some post =>
        let chain := node.chainAt state.headBlockHash post
        -- Step 3 leaves the update of the transaction set to the node.
        --
        -- So the builder of the node gives the transactions, with its choices.
        --
        -- Step 2 recommends a first version with no transaction, which the update replaces.
        --
        -- EthLib keeps only the latest version: the builder's, else the one with no transaction.
        match buildPayloadOnChain chain version decoded (builder decoded).1 (builder decoded).2 with
        | .ok ⟨fork, built⟩ =>
          -- From `engine_getPayloadV3`, steps 2 to 4 require a matching bundle.
          --
          -- The node checks it on retrieval.
          --
          -- Step 5 of that version recommends no override without a heuristic.
          let stored : StoredPayload :=
            { fork, built, bundle := (builder decoded).1.bundle, shouldOverrideBuilder := false }
          { node with builds := (id, stored) :: node.builds }
        | .error _ =>
          -- The version with no transaction keeps the builder's other choices.
          --
          -- So it fails too when they do, for instance on extra data of more than 32 bytes.
          match buildPayloadOnChain chain version decoded (Builder.empty builder decoded).1
              (Builder.empty builder decoded).2 with
          -- A version with no transaction has no blob, so its bundle is empty.
          | .ok ⟨fork, built⟩ =>
            let stored : StoredPayload :=
              { fork, built, bundle := (Builder.empty builder decoded).1.bundle
                shouldOverrideBuilder := false }
            { node with builds := (id, stored) :: node.builds }
          | .error _ => node
      | _, _ => node
    | _ => node

/-- A forkchoice update returns a payload ID only when the node holds a build under it.

With no build stored under a fresh ID, the node returns an error and keeps the applied update. -/
def forkchoiceUpdatedBuildStep (node : Node) (builder : Builder) (version : Nat) (params : Json) :
    Except EngineError ForkchoiceUpdatedResponse × Node :=
  match node.forkchoiceUpdatedStep version params with
  | (.ok { payloadStatus, payloadId := some id }, next) =>
    let stored := next.storeBuild builder version params id
    -- `engine_forkchoiceUpdatedV1`, step 9 permits an ID only after building has begun.
    --
    -- The method's error is set when an exception happens while it starts the build.
    --
    -- Step 10 asks for an error object when a step fails outside the normal flow of the method.
    --
    -- EthLib answers `-32603`, internal error, of the table of errors in `common.md`.
    (if (stored.payloadStore id).isSome then .ok { payloadStatus, payloadId := some id }
     else .error .internalError, stored)
  | other => other

/-- The node after it adopts the custody columns that an update gives, if it gives any. -/
def adoptCustody (node : Node) (columns : Option (Vector UInt8 16)) : Node :=
  -- `engine_forkchoiceUpdatedV4`, step 3.2: the node adopts the given custody set.
  --
  -- EIP-8070, step 4: the set that the node holds already leaves it as it was.
  --
  -- Step 3 applies only to columns that are not `null`.
  --
  -- The method reads `null` as a consensus layer without custody services.
  --
  -- EIP-8070 reads it as no update.
  --
  -- EthLib follows EIP-8070, step 4: `null` changes nothing.
  { node with custody := columns.or node.custody }

/-- The step of `engine_forkchoiceUpdated` with its custody set: the response, and the next node.

The response is that of the update that builds, and so is the next node, apart from its custody.

The node then adopts the custody columns of the request, whatever the response.

That reading of the Engine API is EthLib's: no source says it for an error of the update. -/
def forkchoiceUpdatedCustodyStep (node : Node) (builder : Builder) (version : Nat)
    (params : Json) : Except EngineError ForkchoiceUpdatedResponse × Node :=
  -- `engine_forkchoiceUpdatedV4`, step 3.4: the custody set updates apart from the update.
  --
  -- So the update and its build run first, and neither reads the custody set.
  let (answer, next) := node.forkchoiceUpdatedBuildStep builder version params
  -- Step 3.2: the node adopts the custody columns of the request.
  --
  -- Step 3.4 says only that the adoption never changes the answer.
  --
  -- It does not say that an answer of `-38002`, `-38003`, `-38005` or `-32603` cancels it.
  --
  -- EthLib's choice: the node adopts the columns whatever the answer.
  --
  -- EIP-8070, step 2: every later sampling request uses that set.
  --
  -- A request whose parameters do not decode gives no columns, so the node keeps its set.
  --
  -- The sources do not say whether such a request changes the custody set.
  --
  -- EthLib's choice: it does not.
  (answer, next.adoptCustody (forkchoiceUpdatedCustody version params))

/-- The step of `engine_getPayload`: the build of a payload ID, and the node as it was.

The trusted setup checks the proofs of the blobs, from version 3. -/
def getPayloadStep (node : Node) (setup : TrustedSetup) (version : Nat) (id : PayloadId) :
    Except GetPayloadError GetPayloadResponse × Node :=
  -- A request for a payload reads the builds, and leaves the node as it was.
  (getPayload node.config setup node.payloadStore version id, node)

end Node

end EthLib.Engine
