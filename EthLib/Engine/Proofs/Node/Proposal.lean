module

public import EthLib.Engine.Proofs.BuildPayload
public import EthLib.Engine.Proofs.GetPayload
public import EthLib.Engine.Proofs.Node

/-!
# Proofs: a proposal on an execution node

A proposer's execution layer builds a block in three calls, and the block is then valid.

An update with payload attributes answers a payload ID, and a request for that ID gives the payload.

The payload sent back for validation is valid with its own hash, on a consistent node.

Sources, at commit `074c220` of execution-apis:

- the [payload building][building] of Paris
- the method [`engine_getPayloadV1`][get] of Paris

[building]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-building
[get]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_getpayloadv1
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Cryptography.Kzg (TrustedSetup kzgCommitmentToVersionedHash)
open EthLib.Execution.Blocks (Block)
open EthLib.Execution.Transactions (Transaction validateBlobs)

namespace Node

variable {node : Node} {version : Nat} {params : Lean.Json}

/-! ## Consistent nodes -/

/-- A node is consistent when each known block is under its own hash, with sound totals.

A block from Paris on needs nothing more.

An older block is not accepted, and its total difficulty is at least its difficulty.

The total that it records for its parent is then its own total minus its difficulty. -/
@[expose] def Consistent (node : Node) : Prop :=
  ∀ (hash : Hash32) b, node.blocks[hash]? = some b →
    b.toRecentBlock.header.hash = .ok hash ∧
      (.paris ≤ b.toRecentBlock.fork ∨ b.validity.isAccepted = false ∧
        ∃ total, b.powTotalDifficulty = some (total, total - b.toRecentBlock.header.difficulty) ∧
          b.toRecentBlock.header.difficulty ≤ total)

/-- A node that starts from a block is consistent. -/
theorem consistent_of_ofAnchor {config : ChainConfig} {transition : TransitionConfiguration}
    {anchor : Execution.Blocks.RecentBlock} {post : Execution.State.State} {total : Nat}
    (h : Node.ofAnchor config transition anchor post total = some node) : node.Consistent := by
  unfold ofAnchor at h
  cases hh : anchor.header.hash with
  | error e => simp [hh, Except.toOption] at h
  | ok hash =>
    cases hc : commitsToEmptyBody anchor
    · simp [hh, hc, Except.toOption] at h
    simp only [hh, hc, Except.toOption] at h
    -- The node knows the anchor alone, under its hash.
    have hOne : ∀ pow, (.paris ≤ anchor.fork ∨
        ∃ total, pow = some (total, total - anchor.header.difficulty) ∧
          anchor.header.difficulty ≤ total) →
        (⟨config, transition, (∅ : ByHash KnownBlock).insert hash
          ⟨⟨_, ⟨anchor.header, [], anchor.ommers, fun _ => []⟩⟩, pow, .valid post⟩,
          ⟨hash, ZERO_HASH, ZERO_HASH⟩, none, [], none⟩ : Node).Consistent := by
      intro pow hp other b hb
      by_cases hne : other = hash
      · subst hne
        simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hb
        subst hb
        exact ⟨hh, hp.imp_right fun h => ⟨rfl, h⟩⟩
      · simp [ByHash.getElem?_insert_of_ne _ _ hne] at hb
    by_cases hp : anchor.fork < .paris
    · by_cases hd : anchor.header.difficulty ≤ total
      · simp only [hp, hd, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        exact hOne _ (.inr ⟨total, rfl, hd⟩)
      · simp [hp, hd] at h
    · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h
      subst h
      exact hOne _ (.inl (Nat.not_lt.mp hp))

/-- A node with the known blocks of a consistent node is consistent. -/
private theorem Consistent.of_blocks {node' : Node} (hc : node.Consistent)
    (h : node'.blocks = node.blocks) : node'.Consistent := by
  intro hash b hb
  rw [h] at hb
  exact hc hash b hb

/-- Recording a block from Paris on, under its own hash, keeps a node consistent. -/
private theorem Consistent.recordBlock {hash : Hash32} {b : KnownBlock} (hc : node.Consistent)
    (hHash : b.toRecentBlock.header.hash = .ok hash) (hFork : .paris ≤ b.toRecentBlock.fork) :
    (node.recordBlock hash b).Consistent := by
  intro other c hl
  by_cases hne : other = hash
  · subst hne
    simp only [Node.recordBlock, Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hl
    subst hl
    exact ⟨hHash, .inl hFork⟩
  · rw [recordBlock_lookup_of_ne _ _ hne] at hl
    exact hc other c hl

/-- Recording an execution of a block from Paris on, under its own hash, keeps consistency. -/
private theorem Consistent.recordExecution {hash : Hash32}
    {block : (fork : Fork) × Block fork Transaction}
    {status : PayloadStatus}
    {next : Option ImportedPayload}
    (hc : node.Consistent) (hHash : block.2.header.hash = .ok hash) (hFork : .paris ≤ block.1) :
    (node.recordExecution hash block status next).Consistent := by
  unfold Node.recordExecution
  split
  · exact Consistent.recordBlock hc hHash hFork
  · split
    · exact Consistent.recordBlock hc hHash hFork
    · exact hc

/-- A run of a block from Paris on, under its own hash, keeps a node consistent. -/
private theorem Consistent.executeOn {hash : Hash32}
    {block : (fork : Fork) × Block fork Transaction}
    {post : Execution.State.State} (hc : node.Consistent) (hHash : block.2.header.hash = .ok hash)
    (hFork : .paris ≤ block.1) :
    (node.executeOn hash block post version params).2.Consistent := by
  simp only [Node.executeOn]
  split
  · exact hc
  · exact Consistent.recordExecution hc hHash hFork

/-- The answer by the parent of a block from Paris on, under its own hash, keeps consistency. -/
private theorem Consistent.newPayloadOnParent {hash : Hash32}
    {block : (fork : Fork) × Block fork Transaction}
    (hc : node.Consistent)
    (hHash : block.2.header.hash = .ok hash) (hFork : .paris ≤ block.1) :
    (node.newPayloadOnParent hash block version params).2.Consistent := by
  simp only [Node.newPayloadOnParent]
  split
  · split
    · exact Consistent.executeOn hc hHash hFork
    · exact Consistent.recordBlock hc hHash hFork
  · exact Consistent.recordBlock hc hHash hFork
  · exact Consistent.recordBlock hc hHash hFork
  · exact hc

/-- Validation of a chain keeps a node consistent. -/
private theorem Consistent.validateChain (hc : node.Consistent) (fuel : Nat) (hash : Hash32) :
    (node.validateChain fuel hash).Consistent := by
  induction fuel generalizing node hash with
  | zero => exact hc
  | succ fuel ih =>
    simp only [Node.validateChain]
    split
    · rename_i block pow v p hb
      obtain ⟨hHash, hFork⟩ := hc hash _ hb
      -- An accepted block of a consistent node is from Paris on.
      have hFork : .paris ≤ block.1 := by
        rcases hFork with h | ⟨h, -⟩
        · exact h
        · simp [Validity.isAccepted] at h
      have hc' := ih hc block.2.header.parentHash
      split
      · exact Consistent.executeOn hc' hHash hFork
      · exact Consistent.recordBlock hc' hHash hFork
      · exact hc'
    · exact hc

/-- The validation of an update keeps a node consistent. -/
private theorem Consistent.validateHead (hc : node.Consistent) :
    (node.validateHead version params).Consistent := by
  unfold Node.validateHead
  split
  · exact Consistent.validateChain hc _ _
  · exact hc

/-- A step of `engine_newPayload` keeps a node consistent. -/
theorem Consistent.newPayloadStep (hc : node.Consistent) :
    (node.newPayloadStep version params).2.Consistent := by
  unfold Node.newPayloadStep
  split
  · exact hc
  · exact hc
  · rename_i checked hCheck
    dsimp only
    split
    · exact hc
    · rename_i hash hHash
      split
      · exact hc
      · exact hc
      -- A checked payload is from Paris on, since some version takes its fork.
      · exact Consistent.newPayloadOnParent hc hHash
          ((exists_acceptsNewPayloadFork_iff checked.fork).mp ⟨_, checked.accepted⟩)

/-- A step of `engine_forkchoiceUpdated` keeps a node consistent. -/
theorem Consistent.forkchoiceUpdatedStep (hc : node.Consistent) :
    (node.forkchoiceUpdatedStep version params).2.Consistent := by
  have hv := Consistent.validateHead (version := version) (params := params) hc
  simp only [Node.forkchoiceUpdatedStep]
  split
  · exact hv
  · simp only [Node.forkchoiceUpdatedOnValidatedHead]
    split
    · exact Consistent.of_blocks hv rfl
    · exact hv

/-- A step of `engine_forkchoiceUpdated` that builds keeps a node consistent. -/
theorem Consistent.forkchoiceUpdatedBuildStep (hc : node.Consistent) (builder : Builder) :
    (node.forkchoiceUpdatedBuildStep builder version params).2.Consistent := by
  exact Consistent.of_blocks (Consistent.forkchoiceUpdatedStep hc)
    (forkchoiceUpdatedBuildStep_keeps _ _ _ _).1

/-- Every node that the steps reach from a consistent node is consistent. -/
theorem Reachable.consistent {start : Node} (hs : start.Consistent) (hr : Reachable start node) :
    node.Consistent := by
  induction hr with
  | refl => exact hs
  | newPayload version params _ ih => exact Consistent.newPayloadStep ih
  | forkchoiceUpdated version params _ ih => exact Consistent.forkchoiceUpdatedStep ih
  | forkchoiceUpdatedBuild builder version params _ ih =>
    exact Consistent.forkchoiceUpdatedBuildStep ih builder
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ih

/-! ## The proposal -/

/-- An update that answers a payload ID applies the head of its request, after the validation. -/
private theorem forkchoiceUpdatedStep_of_payloadId {status : PayloadStatus} {pid : PayloadId}
    -- The update answers the payload ID `pid`.
    (h : (node.forkchoiceUpdatedStep version params).1 =
      .ok { payloadStatus := status, payloadId := some pid }) :
    -- The parameters decode to a forkchoice state `state` and attributes.
    ∃ state attributes st, forkchoiceUpdatedParams version params = .ok (state, attributes) ∧
      -- The method on the validated node applies the head of that state.
      Engine.forkchoiceUpdated (node.validateHead version params).transition
        (node.validateHead version params).payloadTree (node.validateHead version params).finalized
        state = .ok { payloadStatus := st, head := some state.headBlockHash } ∧
      -- The next node is the validated node with that state applied.
      (node.forkchoiceUpdatedStep version params).2 =
        (node.validateHead version params).applyForkchoice state := by
  cases hA : (node.validateHead version params).headAccepted version params
  · rw [forkchoiceUpdatedStep_answer _ _ _ hA] at h
    cases hCall : forkchoiceUpdatedCall (node.validateHead version params).config
      (node.validateHead version params).transition version
      (node.validateHead version params).payloadTree (node.validateHead version params).finalized
      params with
    | error e => simp [hCall, Functor.map, Except.map] at h
    | ok r =>
      simp only [hCall, Functor.map, Except.map, Except.ok.injEq] at h
      obtain ⟨state, attributes, st, head, hp, hf, -, h2⟩ := forkchoiceUpdatedCall_ok_cases hCall
      -- A payload ID needs attributes, which the call returns only with an applied head.
      rcases h2 with h2 | ⟨j, hd, known, decoded, a, -, rfl, -⟩
      · cases head <;> simp [forkchoiceUpdatedResponse, h2] at h
      · obtain ⟨rfl, -⟩ := valid_of_forkchoiceUpdated hf
        exact ⟨state, attributes, st, hp, hf, forkchoiceUpdatedStep_of_applied hA hp hf⟩
  · rw [forkchoiceUpdatedStep_of_headAccepted _ _ _ hA] at h
    simp at h

/-- The stored build of an update is the build on the head of the node after the build. -/
theorem build_of_forkchoiceUpdatedBuildStep {builder : Builder} {status : PayloadStatus}
    {pid : PayloadId} {next : Node} {stored : StoredPayload}
    -- The update that builds answers the payload ID `pid` and gives the node `next`.
    (hStep : node.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, next))
    -- The node held no build under that ID before.
    (hNone : node.builds.lookup pid = none)
    -- The node `next` stores the build `stored` under that ID.
    (hStored : next.payloadStore pid = some stored) :
    -- The parameters decode to a forkchoice state and payload attributes.
    ∃ state j decoded post b, forkchoiceUpdatedParams version params = .ok (state, some j) ∧
      -- The version decodes the attributes as `decoded`.
      payloadAttributesOfVersion version j = .ok decoded ∧
      -- The node `next` has the head of the request as its head.
      next.forkchoice.headBlockHash = state.headBlockHash ∧
      -- That head is a known valid block, with the state `post` after it.
      next.blocks[state.headBlockHash]? = some b ∧ b.validity = .valid post ∧
      -- Building on the chain of `next` at that head, with attributes and builder, gives `stored`.
      (buildPayloadOnChain (next.chainAt state.headBlockHash post) version decoded
          (builder decoded).1 (builder decoded).2 = .ok ⟨stored.fork, stored.built⟩ ∨
        -- Or that build fails,
        (∃ e, buildPayloadOnChain (next.chainAt state.headBlockHash post) version decoded
          (builder decoded).1 (builder decoded).2 = .error e) ∧
        -- and the build with the builder's choices and no transaction gives `stored`.
        buildPayloadOnChain (next.chainAt state.headBlockHash post) version decoded
          (Builder.empty builder decoded).1 [] = .ok ⟨stored.fork, stored.built⟩) := by
  obtain ⟨state, j, decoded, post, b, hp, hd, hb, hv, -, hbuild⟩ :=
    payloadStore_of_forkchoiceUpdatedBuildStep hStep hNone hStored
  have hAns : (node.forkchoiceUpdatedStep version params).1 =
      .ok { payloadStatus := status, payloadId := some pid } := by
    rw [← forkchoiceUpdatedBuildStep_answer _ builder, hStep]
  obtain ⟨state', attributes, st, hp', -, hMid⟩ := forkchoiceUpdatedStep_of_payloadId hAns
  rw [hp] at hp'
  cases hp'
  -- The build only adds to the builds of the node after the update.
  obtain ⟨hBlocks, hConfig, hFc⟩ := forkchoiceUpdatedBuildStep_keeps node builder version params
  simp only [hStep] at hBlocks hConfig hFc
  have hChain : next.chainAt state.headBlockHash post =
      (node.forkchoiceUpdatedStep version params).2.chainAt state.headBlockHash post := by
    simp only [chainAt, recentTo, payloadTree, hBlocks, hConfig]
  refine ⟨state, j, decoded, post, b, hp, hd, ?_, ?_, hv, ?_⟩
  · rw [hFc, hMid]
    rfl
  · rw [hBlocks]
    exact hb
  · rw [hChain]
    exact hbuild

/-- A fresh ID holds the build on the head of the update, with the bundle of the same builder call.
-/
theorem payloadStore_of_buildPayloadOnChain
    -- The update, its decoded input and the state after the head.
    {builder : Builder} {status : PayloadStatus} {pid : PayloadId} {next : Node}
    {state : ForkchoiceState} {j : Lean.Json} {decoded : Σ f, PayloadAttributes f}
    {post : Execution.State.State} {fork : Fork} {built : BuiltPayload fork}
    -- The update answers an ID and leaves the node at `next`.
    (step : node.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, next))
    -- No earlier build holds the ID.
    (fresh : node.builds.lookup pid = none)
    -- The request gives the head and attributes.
    (request : forkchoiceUpdatedParams version params = .ok (state, some j))
    -- The version decodes those attributes.
    (attrs : payloadAttributesOfVersion version j = .ok decoded)
    -- The updated node knows the state after the head.
    (head : next.validPostState state.headBlockHash = some post)
    -- The builder's choices and transactions give this block on the chain of that head.
    (build : buildPayloadOnChain (next.chainAt state.headBlockHash post) version decoded
      (builder decoded).1 (builder decoded).2 = .ok ⟨fork, built⟩) :
    -- The ID holds the block, the builder's bundle and no override of an external builder.
    next.payloadStore pid = some
      { fork, built, bundle := (builder decoded).1.bundle, shouldOverrideBuilder := false } := by
  -- Storing the build preserves the head's chain and state.
  obtain ⟨blocks, config, _⟩ := forkchoiceUpdatedBuildStep_keeps node builder version params
  simp only [step] at blocks config
  let mid := (node.forkchoiceUpdatedStep version params).2
  have update : node.forkchoiceUpdatedStep version params =
      (.ok { payloadStatus := status, payloadId := some pid }, mid) := by
    refine Prod.ext ?_ rfl
    rw [← forkchoiceUpdatedBuildStep_answer _ builder, step]
  have put : mid.storeBuild builder version params pid = next := by
    rw [forkchoiceUpdatedBuildStep, update] at step
    exact congrArg Prod.snd step
  -- The update alone keeps the builds, so the ID is still fresh when storage begins.
  have miss : mid.builds.lookup pid = none := by
    rw [show mid.builds = node.builds from forkchoiceUpdatedStep_builds node version params]
    exact fresh
  have postState : mid.validPostState state.headBlockHash = some post := by
    simpa only [validPostState, blocks] using head
  have chain : next.chainAt state.headBlockHash post = mid.chainAt state.headBlockHash post := by
    simp only [chainAt, recentTo, payloadTree, blocks, config, mid]
  rw [chain] at build
  rw [← put]
  simp [storeBuild, miss, request, attrs, postState, build, payloadStore]

/-- After an update answers a payload ID, no later request for that ID is unknown payload.

That holds when a block with the builder's choices and no transaction builds on the head.

That block keeps the builder's other choices, so it fails when they do.

For instance, it fails on extra data of more than 32 bytes.

Payload building, step 2 recommends that first version.

So when the build with the builder's transactions fails, that first version is served. -/
theorem getPayloadStep_ne_unknownPayload_of_forkchoiceUpdatedBuildStep
    -- The update, its decoded input and the state after the head.
    {builder : Builder} {status : PayloadStatus} {pid : PayloadId} {next : Node}
    {state : ForkchoiceState} {j : Lean.Json} {decoded : Σ f, PayloadAttributes f}
    {post : Execution.State.State} {built : Σ fork, BuiltPayload fork}
    -- The node after later calls, the trusted setup and the version of the request.
    {later : Node} {setup : TrustedSetup} {getVersion : Nat}
    -- The update answers the ID `pid` and leaves the node at `next`.
    (step : node.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, next))
    -- The request gives the head and attributes.
    (request : forkchoiceUpdatedParams version params = .ok (state, some j))
    -- The version decodes those attributes.
    (attrs : payloadAttributesOfVersion version j = .ok decoded)
    -- The updated node knows the state after the head.
    (head : next.validPostState state.headBlockHash = some post)
    -- The builder's choices with no transaction give a block on the chain of that head.
    (empty : buildPayloadOnChain (next.chainAt state.headBlockHash post) version decoded
      (Builder.empty builder decoded).1 [] = .ok built)
    -- Any sequence of later calls leads from `next` to `later`.
    (reach : Reachable next later) :
    -- A request for the ID at `later` does not answer `-38001`, unknown payload.
    (later.getPayloadStep setup getVersion pid).1 ≠ .error (.engine (.unknownPayload pid)) := by
  -- It suffices that `next` holds a build under the ID, since every later node keeps it.
  suffices held : ∃ stored, next.payloadStore pid = some stored by
    obtain ⟨stored, h⟩ := held
    rw [getPayloadStep_eq, Ne, getPayload_eq_unknownPayload_iff,
      reach.payloadStore_of_some h]
    simp
  cases fresh : node.builds.lookup pid with
  -- A build that the node held stays under the ID.
  | some stored =>
    refine ⟨stored, ?_⟩
    have h := forkchoiceUpdatedBuildStep_payloadStore_of_some (builder := builder)
      (version := version) (params := params) (show node.payloadStore pid = some stored from fresh)
    rwa [step] at h
  -- Otherwise the update stores the builder's build, or else the one with no transaction.
  | none =>
    obtain ⟨blocks, config, _⟩ := forkchoiceUpdatedBuildStep_keeps node builder version params
    simp only [step] at blocks config
    let mid := (node.forkchoiceUpdatedStep version params).2
    have update : node.forkchoiceUpdatedStep version params =
        (.ok { payloadStatus := status, payloadId := some pid }, mid) := by
      refine Prod.ext ?_ rfl
      rw [← forkchoiceUpdatedBuildStep_answer _ builder, step]
    have put : mid.storeBuild builder version params pid = next := by
      rw [forkchoiceUpdatedBuildStep, update] at step
      exact congrArg Prod.snd step
    have miss : mid.builds.lookup pid = none := by
      rw [show mid.builds = node.builds from forkchoiceUpdatedStep_builds node version params]
      exact fresh
    have postState : mid.validPostState state.headBlockHash = some post := by
      simpa only [validPostState, blocks] using head
    have chain : next.chainAt state.headBlockHash post = mid.chainAt state.headBlockHash post := by
      simp only [chainAt, recentTo, payloadTree, blocks, config, mid]
    rw [chain] at empty
    rw [← put]
    cases mine : buildPayloadOnChain (mid.chainAt state.headBlockHash post) version decoded
        (builder decoded).1 (builder decoded).2 with
    | ok x => simp [storeBuild, miss, request, attrs, postState, mine, payloadStore]
    | error e =>
      simp only [Builder.empty] at empty
      simp [storeBuild, miss, request, attrs, postState, mine, payloadStore, Builder.empty, empty]

/-- From version 3, a fresh build serves its builder's bundle or reports its validation error.

The bundle lemmas of the method then give the hash order, the counts and the KZG check. -/
theorem getPayloadStep_of_buildPayloadOnChain
    -- The update, its decoded input and the state after the head.
    {builder : Builder} {status : PayloadStatus} {pid : PayloadId} {next : Node}
    {state : ForkchoiceState} {j : Lean.Json} {decoded : Σ f, PayloadAttributes f}
    {post : Execution.State.State}
    -- The build and its payload form, the trusted setup and the version of the request.
    {fork : Fork} {built : BuiltPayload fork} {payload : ExecutionPayload fork}
    {setup : TrustedSetup} {getVersion : Nat}
    -- The update answers an ID and leaves the node at `next`.
    (step : node.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, next))
    -- No earlier build holds the ID.
    (fresh : node.builds.lookup pid = none)
    -- The request gives the head and attributes.
    (request : forkchoiceUpdatedParams version params = .ok (state, some j))
    -- The version decodes those attributes.
    (attrs : payloadAttributesOfVersion version j = .ok decoded)
    -- The updated node knows the state after the head.
    (head : next.validPostState state.headBlockHash = some post)
    -- The builder's choices and transactions give this block on the chain of that head.
    (build : buildPayloadOnChain (next.chainAt state.headBlockHash post) version decoded
      (builder decoded).1 (builder decoded).2 = .ok ⟨fork, built⟩)
    -- The requested version returns a bundle.
    (withBlobs : 3 ≤ getVersion)
    -- The request accepts this fork.
    (accepts : acceptsGetPayloadFork getVersion fork = true)
    -- The block value fits its 256 bits.
    (value : built.blockValue < 2 ^ 256)
    -- The block has a payload form.
    (form : payloadOfBlock built.block = some payload) :
    -- The stored build carries the bundle from the same builder call.
    let bundle := (builder decoded).1.bundle
    let stored : StoredPayload := { fork, built, bundle, shouldOverrideBuilder := false }
    -- The bundle check uses the versioned hashes of the built block.
    match validateBlobs setup fork built.block.blobVersionedHashes
        bundle.blobs bundle.commitments bundle.proofs with
    -- A bad count, hash or proof gives the same error and leaves the node unchanged.
    | .error e => next.getPayloadStep setup getVersion pid = (.error (.bundle e), next)
    -- Otherwise the request returns the exact build and its payload without changing the node.
    | .ok () => next.getPayloadStep setup getVersion pid = (.ok { stored, payload }, next) := by
  intro bundle stored
  have saved : next.payloadStore pid = some stored :=
    payloadStore_of_buildPayloadOnChain step fresh request attrs head build
  -- The successful build fixes the active fork and the shape of the requests.
  obtain ⟨_, _, _, _, _, _, builtOk⟩ := buildPayload_of_buildPayloadOnChain build
  have active : next.config.activeFork built.block.header.number
      built.block.header.timestamp.toNat = some fork :=
    (Execution.Blocks.stateTransition_eq_ok (stateTransition_of_buildPayload builtOk)).1
  have requests := requestsFitFork_of_buildPayload builtOk
  -- The payload recovers the block, so the header check succeeds before the bundle check.
  have paris := ((acceptsGetPayloadFork_eq_true_iff _ _).mp accepts).2.2.1
  have encoded : ExecutionPayload.ofBlock paris built.block = some payload := by
    simp only [payloadOfBlock, paris, dite_true] at form
    exact (Option.filter_eq_some_iff.mp form).1
  have header : stored.blockOfPayload payload = .ok built.block :=
    toBlock_of_buildPayload builtOk paris encoded
  cases check : validateBlobs setup fork built.block.blobVersionedHashes
      bundle.blobs bundle.commitments bundle.proofs with
  | error e =>
    exact Prod.ext (getPayload_eq_error_of_validateBlobs_eq_error saved active accepts requests
      value form header withBlobs check) rfl
  | ok u =>
    refine Prod.ext ?_ rfl
    simp [getPayloadStep_eq, getPayload, saved, stored, active, accepts, requests, value, form,
      header, withBlobs, check, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- An update that applies a head has a chain that passes the terminal block check. -/
private theorem chainPassesTerminalCheck_of_forkchoiceUpdated
    {transition : TransitionConfiguration} {tree : PayloadTree} {finalized : Option Hash32}
    {state : ForkchoiceState} {status : PayloadStatus} {head : Hash32}
    (hf : Engine.forkchoiceUpdated transition tree finalized state =
      .ok { payloadStatus := status, head := some head }) :
    chainPassesTerminalCheck transition tree state.headBlockHash = true := by
  cases hT : chainPassesTerminalCheck transition tree state.headBlockHash
  · unfold Engine.forkchoiceUpdated at hf
    split at hf
    · simp [pure, Except.pure] at hf
    · simp [hT, pure, Except.pure] at hf
  · rfl

/-- The payload of an update's build, sent back for validation, is valid with its own hash. -/
theorem newPayloadStep_of_getPayloadStep {builder : Builder} {status : PayloadStatus}
    {pid : PayloadId} {next : Node} {setup : TrustedSetup} {version' version'' : Nat}
    {r : GetPayloadResponse}
    -- The node is consistent: each known block is under its own hash, with sound totals.
    (hc : node.Consistent)
    -- The update that builds answers the payload ID `pid` and gives the node `next`.
    (hStep : node.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, next))
    -- The node held no build under that ID before.
    (hNone : node.builds.lookup pid = none)
    -- The request for that ID returns the response `r`, with the payload.
    (hGet : (next.getPayloadStep setup version' pid).1 = .ok r)
    -- The version `version''` of the validation takes the fork of the build.
    (accepts : acceptsNewPayloadFork version'' r.stored.fork = true)
    -- The node `next` does not know the block of the payload as invalid.
    (hKnown : ∀ b, next.blocks[r.payload.blockHash]? = some b → b.validity ≠ .invalid) :
    -- The parameters of the update decode to a forkchoice state and payload attributes.
    ∃ state j decoded attributes, forkchoiceUpdatedParams version params = .ok (state, some j) ∧
      -- The version of the update decodes the attributes as `decoded`.
      payloadAttributesOfVersion version j = .ok decoded ∧
      -- At the fork of the build, they are the attributes `attributes`.
      PayloadAttributes.atFork decoded r.stored.fork = some attributes ∧
      -- The block's parent is the head of the update.
      r.stored.built.block.header.parentHash = state.headBlockHash ∧
      -- Its timestamp is that of the attributes.
      r.stored.built.block.header.timestamp.toNat = attributes.timestamp.toNat ∧
      -- Its RANDAO mix is that of the attributes.
      r.stored.built.block.header.prevRandao = attributes.prevRandao ∧
      -- Its withdrawals are those of the attributes.
      r.stored.built.block.withdrawals = attributes.withdrawals ∧
      -- Its parent beacon block root is that of the attributes.
      r.stored.built.block.header.parentBeaconBlockRoot = attributes.parentBeaconBlockRoot ∧
      -- Its slot is that of the attributes, while its fee recipient is the builder's choice.
      r.stored.built.block.header.slotNumber = attributes.slotNumber ∧
      -- The payload, sent back at version `version''`, is valid with its own block hash.
      (next.newPayloadStep version'' (newPayloadParamsJson version'' r.payload
        -- From Glamsterdam, the access list and the slot of the build come with it.
        (if hf : .glamsterdam ≤ r.stored.fork then
          some (r.stored.built.blockAccessList hf, r.stored.built.block.header.slotNumber hf)
        else none)
        -- From version 3, the versioned hashes of the commitments of the bundle follow.
        (r.stored.bundle.commitments.map kzgCommitmentToVersionedHash)
        -- From version 3, the parent beacon block root follows, or zero before Dencun.
        ((sinceValue r.stored.built.block.header.parentBeaconBlockRoot).getD 0)
        -- From version 4, the requests of the build follow.
        r.stored.built.requests)).1 =
          .ok
            { payloadStatus := { status := .valid, latestValidHash := some r.payload.blockHash }
              reason := none } := by
  have hGet' : getPayload next.config setup next.payloadStore version' pid = .ok r := by
    rw [getPayloadStep_eq] at hGet
    exact hGet
  obtain ⟨hStored, -, hServes, -, -, hPay, -, -⟩ := of_getPayload_eq_ok hGet'
  obtain ⟨state, j, decoded, post, b, hp, hd, hFc, hb, hv, hbuilds⟩ :=
    build_of_forkchoiceUpdatedBuildStep hStep hNone hStored
  -- Either build that gives the stored one is a build on the head with some choices.
  obtain ⟨_, _, hbuild⟩ : ∃ choices transactions, buildPayloadOnChain
      (next.chainAt state.headBlockHash post) version decoded choices transactions =
        .ok ⟨r.stored.fork, r.stored.built⟩ := by
    rcases hbuilds with h | ⟨-, h⟩ <;> exact ⟨_, _, h⟩
  -- The update applied the head, on the validated node.
  have hAns : (node.forkchoiceUpdatedStep version params).1 =
      .ok { payloadStatus := status, payloadId := some pid } := by
    rw [← forkchoiceUpdatedBuildStep_answer _ builder, hStep]
  obtain ⟨state', attributes', st, hp', hf, hMid⟩ := forkchoiceUpdatedStep_of_payloadId hAns
  rw [hp] at hp'
  cases hp'
  -- The build changes neither the known blocks nor the configuration of the transition.
  have hBlocks : next.blocks = (node.validateHead version params).blocks := by
    have := (forkchoiceUpdatedBuildStep_keeps node builder version params).1
    simp only [hStep] at this
    rw [this, hMid]
    rfl
  have hTr : next.transition = (node.validateHead version params).transition := by
    have := forkchoiceUpdatedBuildStep_transition node builder version params
    simp only [hStep] at this
    rw [this, hMid]
    rfl
  -- So the chain of the head passes the terminal block check in the tree of the next node.
  have hT := chainPassesTerminalCheck_of_forkchoiceUpdated hf
  rw [show (node.validateHead version params).payloadTree = next.payloadTree by simp only
      [payloadTree, hBlocks],
    ← hTr] at hT
  -- The next node is consistent, so the head is a block under its own hash.
  have hcn : next.Consistent := by
    have := Consistent.forkchoiceUpdatedBuildStep (version := version) (params := params) hc
      builder
    rwa [hStep] at this
  obtain ⟨hHeadHash, hHeadFork⟩ := hcn _ _ hb
  have hRecent : (next.chainAt state.headBlockHash post).recent.getLast? = some b.toRecentBlock :=
    recentTo_getLast? hb
  obtain ⟨parent, attributes, transactions, hLast, hAttr, -, hBuilt⟩ :=
    buildPayload_of_buildPayloadOnChain hbuild
  rw [hRecent] at hLast
  cases hLast
  obtain ⟨-, -, hAt, -⟩ := checkAttributes_eq_ok_iff.mp hAttr
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, parent', hLast', hParentHash, -⟩ :=
    buildPayload_fields hBuilt
  rw [hRecent] at hLast'
  cases hLast'
  -- The built block's parent hash is the hash of the head block.
  have hPar : r.stored.built.block.header.parentHash = state.headBlockHash :=
    Except.ok.inj (hParentHash.symm.trans hHeadHash)
  refine ⟨state, j, decoded, attributes, hp, hd, hAt, hPar, h1, h2, h3, h4, h5, ?_⟩
  -- The stored block comes back from its payload, so the parameters pass the checks.
  have hParis : .paris ≤ r.stored.fork :=
    ((acceptsGetPayloadFork_eq_true_iff version' r.stored.fork).mp hServes).2.2.1
  have hOf : ExecutionPayload.ofBlock hParis r.stored.built.block = some r.payload := by
    simp only [payloadOfBlock, hParis, dite_true] at hPay
    exact (Option.filter_eq_some_iff.mp hPay).1
  have hRound := toBlock_of_buildPayload hBuilt hParis hOf
  -- The checks before execution then give the block of the build.
  have hCheck := checkNewPayload_of_getPayload hGet' hRound accepts
  have hHash := (ExecutionPayload.toBlock_shape hRound).1
  -- The head passes the terminal block check, with its total difficulty.
  have hTerm : ∀ p, (next.chainAt state.headBlockHash post).recent.getLast? = some p →
      passesTerminalCheck next.transition (next.totalDifficulty state.headBlockHash) p = true := by
    intro p hl
    rw [hRecent] at hl
    cases hl
    rcases hHeadFork with hP | ⟨-, total, hPow, hD⟩
    · simp [passesTerminalCheck, hP]
    · have htd : next.totalDifficulty state.headBlockHash = total := by
        simp [totalDifficulty, hb, hPow]
      have hTree : next.payloadTree[state.headBlockHash]? = some b.toKnownPayload := by
        rw [payloadTree_lookup, hb]
        rfl
      rw [chainPassesTerminalCheck_of_lookup hTree hPow] at hT
      simp [passesTerminalCheck, htd, hD, hT]
  -- The node runs the payload on the head, its valid parent, or knows it as valid.
  exact newPayloadStep_valid_of_newPayloadOnChain hCheck hHash
    (by rw [hPar]; exact validPostState_eq_some_iff.mpr ⟨b, hb, hv⟩) (by rw [hPar, hFc]) hKnown
    (by rw [hPar]; exact newPayloadOnChain_of_buildPayload hCheck hBuilt rfl hTerm)

end Node

end EthLib.Engine
