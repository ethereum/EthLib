module

public import EthLib.Engine.Node
public import EthLib.Engine.Proofs.ForkchoiceUpdated
public import EthLib.Engine.Proofs.NewPayload

/-!
# Proofs: the steps of an execution node

Each step answers with the rule of its method, on a view of the node.

A forkchoice update first validates the accepted blocks of the chain of its head.

A block on a parent found invalid is invalid too.

Every step keeps each block that the node knows as valid or invalid, and the configuration.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Execution.Blocks (Block RecentBlock)
open EthLib.Execution.Transactions (Transaction)

namespace Node

variable {node : Node} {version : Nat} {params : Lean.Json}

/-! ## The views -/

/-- The tree holds the blocks that the node knows, each as the forkchoice update reads it. -/
theorem payloadTree_lookup (node : Node) (hash : Hash32) :
    node.payloadTree[hash]? = (node.blocks[hash]?).map (·.toKnownPayload) :=
  Std.TreeMap.getElem?_map

/-- The chain that ends at a known block has that block last. -/
theorem recentTo_getLast? {hash : Hash32} {b : KnownBlock}
    (hb : node.blocks[hash]? = some b) :
    (node.recentTo hash).getLast? = some b.toRecentBlock := by
  have ht : node.payloadTree[hash]? = some b.toKnownPayload := by
    rw [payloadTree_lookup, hb]
    rfl
  have hAnc : ancestors node.payloadTree 255 hash =
      hash :: ancestors node.payloadTree 254 b.toKnownPayload.parentHash := by
    rw [show (255 : Nat) = 254 + 1 from rfl, ancestors, ht]
  rw [recentTo, hAnc, List.filterMap_cons, hb, List.getLast?_reverse]
  simp

/-- The chain that ends at a known block has that block last, the state given and the configuration.
-/
theorem chainAt_last {hash : Hash32} {b : KnownBlock} (post : Execution.State.State)
    (hb : node.blocks[hash]? = some b) :
    (node.chainAt hash post).recent.getLast? = some b.toRecentBlock ∧
      (node.chainAt hash post).state = post ∧ (node.chainAt hash post).config = node.config :=
  ⟨recentTo_getLast? hb, rfl, rfl⟩

/-- Two nodes with the same recent blocks walk the same ancestors from each hash. -/
theorem ancestors_congr {other : Node}
    -- Each hash holds the same header and ommers, or nothing, in both nodes.
    (recent : ∀ y : Hash32, (other.blocks[y]?).map KnownBlock.toRecentBlock =
      (node.blocks[y]?).map KnownBlock.toRecentBlock)
    (n : Nat) (y : Hash32) :
    -- The walks of the same length from the hash agree.
    ancestors other.payloadTree n y = ancestors node.payloadTree n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    have eq := recent y
    simp only [ancestors, payloadTree_lookup]
    cases ha : other.blocks[y]? <;> cases hb : node.blocks[y]? <;>
      simp only [ha, hb, Option.map_some, Option.map_none, Option.some.injEq] at eq ⊢
    · cases eq
    · cases eq
    · simp only [KnownBlock.toKnownPayload, ih]
      rw [eq]

/-- Two nodes give the same chains when they share the configuration and the recent blocks. -/
theorem chainAt_congr {other : Node}
    -- The two nodes have one chain configuration.
    (config : other.config = node.config)
    -- Each hash holds the same header and ommers, or nothing, in both nodes.
    (recent : ∀ y : Hash32, (other.blocks[y]?).map KnownBlock.toRecentBlock =
      (node.blocks[y]?).map KnownBlock.toRecentBlock)
    (hash : Hash32) (post : Execution.State.State) :
    -- The chains that end at the hash agree.
    other.chainAt hash post = node.chainAt hash post := by
  unfold chainAt recentTo
  rw [config, ancestors_congr recent]
  simp only [recent]

/-- A block with a state as a known valid block is a known block whose validity is valid. -/
theorem validPostState_eq_some_iff {hash : Hash32} {post : Execution.State.State} :
    node.validPostState hash = some post ↔
      ∃ b : KnownBlock, node.blocks[hash]? = some b ∧ b.validity = .valid post := by
  unfold validPostState
  split
  · rename_i r p hr
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨_, hr, rfl⟩
    · rintro ⟨b, hb, hv⟩
      rw [hr] at hb
      cases hb
      cases hv
      rfl
  · rename_i hr
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro b hb hv
    obtain ⟨blk, pow, v⟩ := b
    cases hv
    exact hr blk pow post hb

/-! ## `engine_newPayload` -/

/-- A request that the checks refuse gets their error, and the node does not change. -/
theorem newPayloadStep_of_checkNewPayload_error {e : EngineError}
    (h : checkNewPayload node.config version params = .error e) :
    node.newPayloadStep version params = (.error e, node) := by
  simp [newPayloadStep, h]

/-- A payload that fails the checks gets their status and reason, and the node does not change.

The theorem on the checks gives that status: invalid, or an invalid block hash at version 1. -/
theorem newPayloadStep_of_checkNewPayload_invalid {status : PayloadStatus}
    {reason : PayloadError}
    (h : checkNewPayload node.config version params =
      .ok (.error { payloadStatus := status, reason := reason })) :
    node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := some reason }, node) := by
  simp [newPayloadStep, h]

/-- The method on a chain never answers that a payload is accepted. -/
theorem status_ne_accepted_of_newPayloadOnChain {transition : TransitionConfiguration}
    {totalDifficulty : Nat} {chain : Execution.Blocks.BlockChain} {status : PayloadStatus}
    {reason : Option PayloadError} {next : Option ImportedPayload}
    (h : newPayloadOnChain transition totalDifficulty chain version params =
      .ok { payloadStatus := status, reason := reason, imported := next }) :
    status.status ≠ .accepted := by
  unfold newPayloadOnChain at h
  cases hC : checkNewPayload chain.config version params with
  | error e => simp [hC, bind, Except.bind] at h
  | ok r =>
    cases r with
    | error q =>
      obtain ⟨st, re⟩ := q
      simp only [hC, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      rcases (status_of_checkNewPayload hC).2 with hs | ⟨hs, -⟩ <;> simp [hs]
    | ok checked =>
      simp only [hC, bind, Except.bind] at h
      repeat' split at h
      all_goals simp only [pure, Except.pure, Except.ok.injEq] at h
      all_goals obtain ⟨rfl, -, -⟩ := h
      all_goals simp

/-- A run on a known valid parent answers what the method answers on the chain of that parent. -/
theorem executeOn_fst (node : Node) (hash : Hash32)
    (block : (fork : Fork) × Block fork Transaction)
    (post : Execution.State.State) (version : Nat) (params : Lean.Json) :
    (node.executeOn hash block post version params).1 =
      NewPayloadOnChainAnswer.toAnswer <$> newPayloadOnChain node.transition
        (node.totalDifficulty block.2.header.parentHash)
        (node.chainAt block.2.header.parentHash post) version params := by
  simp only [executeOn]
  cases newPayloadOnChain node.transition (node.totalDifficulty block.2.header.parentHash)
    (node.chainAt block.2.header.parentHash post) version params <;> rfl

/-- A payload that the node does not know as valid or invalid gets the answer that its parent gives.

That holds for a new payload and for one that the node keeps as accepted. -/
theorem newPayloadStep_of_fresh {checked : CheckedBlock version} {hash : Hash32}
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    (hHash : checked.block.header.hash = .ok hash)
    (hNew : ∀ b, node.blocks[hash]? = some b → b.validity.isAccepted = true) :
    node.newPayloadStep version params =
      node.newPayloadOnParent hash ⟨checked.fork, checked.block⟩ version params := by
  cases hk : node.blocks[hash]? with
  | none => simp [newPayloadStep, hCheck, hHash, hk]
  | some b =>
    obtain ⟨blk, pow, v⟩ := b
    have hv := hNew _ hk
    cases v with
    | accepted v' p' => simp [newPayloadStep, hCheck, hHash, hk]
    | _ => simp [Validity.isAccepted] at hv

/-- A payload whose parent is unknown is syncing, and the node does not change.

The payload is not one that the node knows as valid or invalid. -/
theorem newPayloadStep_syncing_of_unknown_parent {checked : CheckedBlock version} {hash : Hash32}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The payload is not one that the node knows as valid or invalid.
    (hNew : ∀ b, node.blocks[hash]? = some b → b.validity.isAccepted = true)
    -- The node does not know the parent of the block.
    (hParent : node.blocks[checked.block.header.parentHash]? = none) :
    -- The status is syncing, with no latest valid hash and no reason.
    node.newPayloadStep version params =
      (.ok { payloadStatus := { status := .syncing, latestValidHash := none }, reason := none },
        -- The node does not change.
        node) := by
  rw [newPayloadStep_of_fresh hCheck hHash hNew]
  simp [newPayloadOnParent, hParent]

/-- A payload whose parent is invalid is invalid, and the node keeps it as invalid. -/
theorem newPayloadStep_of_invalid_parent {checked : CheckedBlock version} {hash : Hash32}
    {parent : KnownBlock}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The payload is not one that the node knows as valid or invalid.
    (hNew : ∀ b, node.blocks[hash]? = some b → b.validity.isAccepted = true)
    -- The node knows the parent of the block.
    (hParent : node.blocks[checked.block.header.parentHash]? = some parent)
    -- The node knows that parent as invalid.
    (hInvalid : parent.validity = .invalid) :
    -- The status is invalid, with the parent chain's latest valid block, or zero for proof of work.
    node.newPayloadStep version params =
      (.ok
        { payloadStatus :=
            { status := .invalid
              latestValidHash := latestValidHash node.payloadTree checked.block.header.parentHash }
          reason := none },
        -- The node keeps the payload as invalid.
        node.recordBlock hash ⟨⟨checked.fork, checked.block⟩, none, .invalid⟩) := by
  rw [newPayloadStep_of_fresh hCheck hHash hNew]
  obtain ⟨blk, pow, v⟩ := parent
  simp only at hInvalid
  subst hInvalid
  simp [newPayloadOnParent, hParent]

/-- A payload on the valid head gets the answer of the method on the chain of the head. -/
theorem newPayloadStep_of_head {checked : CheckedBlock version} {hash : Hash32}
    {post : Execution.State.State}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The payload is not one that the node knows as valid or invalid.
    (hNew : ∀ b, node.blocks[hash]? = some b → b.validity.isAccepted = true)
    -- The node knows the parent as valid, with the state `post` after it.
    (hParent : node.validPostState checked.block.header.parentHash = some post)
    -- The parent is the head of the node.
    (hHead : checked.block.header.parentHash = node.forkchoice.headBlockHash) :
    -- The answer is the status and reason of the method on a chain.
    (node.newPayloadStep version params).1 =
      NewPayloadOnChainAnswer.toAnswer <$> newPayloadOnChain node.transition
        -- The total difficulty is that of the head, which only a block of proof of work has.
        (node.totalDifficulty checked.block.header.parentHash)
        -- That chain ends at the head, with the state `post` after it.
        (node.chainAt checked.block.header.parentHash post) version params := by
  rw [newPayloadStep_of_fresh hCheck hHash hNew]
  obtain ⟨⟨blk, pow, v⟩, hb, hv⟩ := validPostState_eq_some_iff.mp hParent
  simp only at hv
  subst hv
  simp only [newPayloadOnParent, hb, ite_eq_left_of_eq_true _ _ (eq_true hHead)]
  exact executeOn_fst _ _ _ _ _ _

/-- A payload off the head, on a known parent that is not invalid, is accepted. -/
theorem newPayloadStep_of_not_head {checked : CheckedBlock version} {hash : Hash32}
    {b : KnownBlock}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The payload is not one that the node knows as valid or invalid.
    (hNew : ∀ b, node.blocks[hash]? = some b → b.validity.isAccepted = true)
    -- The node knows the parent of the block.
    (hParent : node.blocks[checked.block.header.parentHash]? = some b)
    -- Either the parent is valid.
    (hOff : (∃ post, b.validity = .valid post ∧
        -- And it is not the head.
        checked.block.header.parentHash ≠ node.forkchoice.headBlockHash) ∨
      -- Or the parent is accepted itself.
      b.validity.isAccepted = true) :
    -- The status is accepted, with no latest valid hash.
    node.newPayloadStep version params =
      (.ok { payloadStatus := { status := .accepted, latestValidHash := none }, reason := none },
      -- The node keeps the payload as accepted, with its request.
      node.recordBlock hash
        ⟨⟨checked.fork, checked.block⟩, none, .accepted version params⟩) := by
  rw [newPayloadStep_of_fresh hCheck hHash hNew]
  obtain ⟨blk, pow, v⟩ := b
  rcases hOff with ⟨post, hv, hne⟩ | hv
  · simp only at hv
    subst hv
    simp [newPayloadOnParent, hParent, hne]
  · cases v with
    | accepted v' p' => simp [newPayloadOnParent, hParent]
    | _ => simp [Validity.isAccepted] at hv

/-- A payload is accepted, with no latest valid hash, exactly when its parent is off the head. -/
theorem newPayloadStep_accepted_iff {checked : CheckedBlock version} {hash : Hash32}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The payload is not one that the node knows as valid or invalid.
    (hNew : ∀ b, node.blocks[hash]? = some b → b.validity.isAccepted = true) :
    -- The status is accepted, with no latest valid hash, exactly when the conditions below hold.
    (node.newPayloadStep version params).1 =
      .ok { payloadStatus := { status := .accepted, latestValidHash := none }, reason := none } ↔
      -- The node knows the parent of the block.
      ∃ b, node.blocks[checked.block.header.parentHash]? = some b ∧
        -- Either the parent is valid.
        ((∃ post, b.validity = .valid post ∧
          -- And it is not the head.
          checked.block.header.parentHash ≠ node.forkchoice.headBlockHash) ∨
        -- Or the parent is accepted itself.
        b.validity.isAccepted = true) := by
  constructor
  · intro h
    cases hb : node.blocks[checked.block.header.parentHash]? with
    | none =>
      rw [newPayloadStep_syncing_of_unknown_parent hCheck hHash hNew hb] at h
      simp at h
    | some b =>
      refine ⟨b, rfl, ?_⟩
      obtain ⟨blk, pow, v⟩ := b
      cases v with
      | valid post =>
        by_cases hHead : checked.block.header.parentHash = node.forkchoice.headBlockHash
        · -- On the head the payload runs, and the method never answers accepted.
          have hp : node.validPostState checked.block.header.parentHash = some post :=
            validPostState_eq_some_iff.mpr ⟨_, hb, rfl⟩
          rw [newPayloadStep_of_head hCheck hHash hNew hp hHead] at h
          cases hOn : newPayloadOnChain node.transition
              (node.totalDifficulty checked.block.header.parentHash)
              (node.chainAt checked.block.header.parentHash post) version params with
          | error e => simp [hOn, Functor.map, Except.map] at h
          | ok r =>
            obtain ⟨st, re, nx⟩ := r
            simp only [hOn, Functor.map, Except.map, Except.ok.injEq,
              NewPayloadOnChainAnswer.toAnswer, NewPayloadAnswer.mk.injEq] at h
            exact absurd (by rw [h.1]) (status_ne_accepted_of_newPayloadOnChain hOn)
        · exact .inl ⟨post, rfl, hHead⟩
      | invalid =>
        rw [newPayloadStep_of_invalid_parent hCheck hHash hNew hb rfl] at h
        simp at h
      | accepted v' p' => exact .inr rfl
  · rintro ⟨b, hb, hOff⟩
    rw [newPayloadStep_of_not_head hCheck hHash hNew hb hOff]

/-- Every accepted answer has no latest valid hash and no reason, whatever the payload. -/
theorem newPayloadStep_accepted {status : PayloadStatus} {reason : Option PayloadError}
    {next : Node}
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    (hs : status.status = .accepted) :
    status.latestValidHash = none ∧ reason = none := by
  unfold newPayloadStep at h
  cases hC : checkNewPayload node.config version params with
  | error e => simp [hC] at h
  | ok r =>
    cases r with
    | error q =>
      obtain ⟨st, re⟩ := q
      simp only [hC, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      rcases (status_of_checkNewPayload hC).2 with h' | ⟨h', -⟩ <;> rw [h'] at hs <;> cases hs
    | ok checked =>
      simp only [hC] at h
      split at h
      · simp only [Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        cases hs
      · split at h
        · simp only [Prod.mk.injEq, Except.ok.injEq] at h
          obtain ⟨⟨rfl, -⟩, -⟩ := h
          cases hs
        · simp only [Prod.mk.injEq, Except.ok.injEq] at h
          obtain ⟨⟨rfl, -⟩, -⟩ := h
          cases hs
        · dsimp only [newPayloadOnParent] at h
          split at h
          · split at h
            · simp only [executeOn] at h
              split at h
              · simp at h
              · rename_i answer hOn
                obtain ⟨st, re, nx⟩ := answer
                simp only [Prod.mk.injEq, Except.ok.injEq, NewPayloadOnChainAnswer.toAnswer,
                  NewPayloadAnswer.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, -⟩ := h
                exact absurd hs (status_ne_accepted_of_newPayloadOnChain hOn)
            · simp only [Prod.mk.injEq, Except.ok.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, -⟩ := h
              exact ⟨rfl, rfl⟩
          · simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, -⟩ := h
            exact ⟨rfl, rfl⟩
          · simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨⟨rfl, -⟩, -⟩ := h
            cases hs
          · simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨⟨rfl, -⟩, -⟩ := h
            cases hs

/-- A valid payload is known as valid after the step, and its hash is the latest valid hash.

The payload is one that passes the checks, with the hash of its block. -/
theorem validPostState_of_newPayloadStep {checked : CheckedBlock version} {hash : Hash32}
    {status : PayloadStatus} {reason : Option PayloadError} {next : Node}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The step on the payload answers the status `status` and gives the node `next`.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- That status is valid.
    (hValid : status.status = .valid) :
    -- Its latest valid hash is the hash of the payload.
    status.latestValidHash = some hash ∧
      -- The node `next` knows the payload as valid.
      ∃ post, next.validPostState hash = some post := by
  by_cases hFresh : ∀ b, node.blocks[hash]? = some b → b.validity.isAccepted = true
  · rw [newPayloadStep_of_fresh hCheck hHash hFresh] at h
    cases hb : node.blocks[checked.block.header.parentHash]? with
    | none =>
      simp only [newPayloadOnParent, hb, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      cases hValid
    | some b =>
      obtain ⟨blk, pow, v⟩ := b
      cases v with
      | invalid =>
        simp only [newPayloadOnParent, hb, Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        cases hValid
      | accepted v' p' =>
        simp only [newPayloadOnParent, hb, Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        cases hValid
      | valid post =>
        by_cases hHead : checked.block.header.parentHash = node.forkchoice.headBlockHash
        · simp only [newPayloadOnParent, hb, ite_eq_left_of_eq_true _ _ (eq_true hHead),
            executeOn] at h
          split at h
          · simp at h
          · rename_i answer hOn
            obtain ⟨st, re, nx⟩ := answer
            simp only [Prod.mk.injEq, Except.ok.injEq, NewPayloadOnChainAnswer.toAnswer,
              NewPayloadAnswer.mk.injEq] at h
            obtain ⟨⟨rfl, -⟩, rfl⟩ := h
            -- The method on the parent's chain reads the same checks, so it is the same block.
            unfold newPayloadOnChain at hOn
            simp only [show (node.chainAt checked.block.header.parentHash post).config =
              node.config from rfl, hCheck, bind, Except.bind] at hOn
            repeat' split at hOn
            all_goals simp only [pure, Except.pure, Except.ok.injEq] at hOn
            all_goals obtain ⟨rfl, -, rfl⟩ := hOn
            all_goals try (cases hValid; done)
            rename_i post' _
            refine ⟨by simp [hHash, Except.toOption], post', ?_⟩
            exact validPostState_eq_some_iff.mpr
              ⟨⟨⟨checked.fork, checked.block⟩, none, .valid post'⟩,
                by simp [recordExecution, recordBlock], rfl⟩
        · simp only [newPayloadOnParent, hb, hHead, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at h
          obtain ⟨⟨rfl, -⟩, -⟩ := h
          cases hValid
  · simp only [Classical.not_forall] at hFresh
    obtain ⟨⟨blk, pow, v⟩, hk, hv⟩ := hFresh
    cases v with
    | valid post =>
      simp only [newPayloadStep, hCheck, hHash, hk, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, rfl⟩ := h
      exact ⟨rfl, post, validPostState_eq_some_iff.mpr ⟨_, hk, rfl⟩⟩
    | invalid =>
      simp only [newPayloadStep, hCheck, hHash, hk, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      cases hValid
    | accepted v' p' => simp [Validity.isAccepted] at hv

/-! ## Validation of the chain of a head -/

/-- A run changes only the known blocks of the node. -/
theorem executeOn_with_blocks (node : Node) (hash : Hash32)
    (block : (fork : Fork) × Block fork Transaction)
    (post : Execution.State.State) (version : Nat) (params : Lean.Json) :
    { (node.executeOn hash block post version params).2 with blocks := node.blocks } = node := by
  simp only [executeOn]
  split
  · rfl
  · simp only [recordExecution]
    split
    · rfl
    · split <;> rfl

/-- Validation changes only the known blocks of the node. -/
theorem validateChain_with_blocks (node : Node) (fuel : Nat) (hash : Hash32) :
    { node.validateChain fuel hash with blocks := node.blocks } = node := by
  induction fuel generalizing node hash with
  | zero => rfl
  | succ fuel ih =>
    simp only [validateChain]
    split
    · split
      -- The validation of the chain of the parent and the run each change only the known blocks.
      · exact (congrArg (fun later : Node => { later with blocks := node.blocks })
          (executeOn_with_blocks _ _ _ _ _ _)).trans (ih _ _)
      · exact ih _ _
      · exact ih _ _
    · rfl

/-- The validation of an update changes only the known blocks of the node. -/
theorem validateHead_with_blocks (node : Node) (version : Nat) (params : Lean.Json) :
    { node.validateHead version params with blocks := node.blocks } = node := by
  simp only [validateHead]
  split
  · exact validateChain_with_blocks _ _ _
  · rfl

/-- The validation of an update keeps the configuration of the transition. -/
theorem validateHead_transition (node : Node) (version : Nat) (params : Lean.Json) :
    (node.validateHead version params).transition = node.transition :=
  (congrArg Node.transition (validateHead_with_blocks node version params) :)

/-- Recording a block keeps every other known block as it was. -/
theorem recordBlock_lookup_of_ne {hash other : Hash32} (node : Node) (b : KnownBlock)
    (hne : other ≠ hash) : (node.recordBlock hash b).blocks[other]? = node.blocks[other]? :=
  ByHash.getElem?_insert_of_ne _ _ hne

/-- A run keeps every other known block as it was. -/
theorem executeOn_lookup_of_ne {hash other : Hash32} (node : Node)
    (block : (fork : Fork) × Block fork Transaction)
    (post : Execution.State.State) (version : Nat) (params : Lean.Json) (hne : other ≠ hash) :
    (node.executeOn hash block post version params).2.blocks[other]? =
      node.blocks[other]? := by
  simp only [executeOn]
  split
  · rfl
  · simp only [recordExecution]
    split
    · exact recordBlock_lookup_of_ne _ _ hne
    · split
      · exact recordBlock_lookup_of_ne _ _ hne
      · rfl

/-- Validation keeps each known block that is not accepted as it was. -/
theorem validateChain_lookup {node : Node} {fuel : Nat} {hash other : Hash32} {b : KnownBlock}
    (h : node.blocks[other]? = some b) (hb : b.validity.isAccepted = false) :
    (node.validateChain fuel hash).blocks[other]? = some b := by
  induction fuel generalizing node hash with
  | zero => exact h
  | succ fuel ih =>
    simp only [validateChain]
    split
    · rename_i block pow version params hk
      have hInner := ih (hash := block.2.header.parentHash) h
      -- Validation records only the accepted block, which is not this one.
      have hne : other ≠ hash := by
        rintro rfl
        rw [hk] at h
        cases h
        simp [Validity.isAccepted] at hb
      split
      · rw [executeOn_lookup_of_ne _ _ _ _ _ hne, hInner]
      · rw [recordBlock_lookup_of_ne _ _ hne, hInner]
      · exact hInner
    · exact h

/-- Validation keeps each valid block of the node valid, with the same state after it. -/
theorem validateChain_validPostState {node : Node} {fuel : Nat} {hash other : Hash32}
    {post : Execution.State.State} (h : node.validPostState other = some post) :
    (node.validateChain fuel hash).validPostState other = some post := by
  obtain ⟨b, hb, hv⟩ := validPostState_eq_some_iff.mp h
  exact validPostState_eq_some_iff.mpr
    ⟨b, validateChain_lookup hb (by simp [hv, Validity.isAccepted]), hv⟩

/-- The validation of an update keeps the forkchoice state and the known finalized block. -/
theorem validateHead_forkchoice (node : Node) (version : Nat) (params : Lean.Json) :
    (node.validateHead version params).forkchoice = node.forkchoice ∧
      (node.validateHead version params).finalized = node.finalized :=
  ⟨(congrArg Node.forkchoice (validateHead_with_blocks node version params) :),
    (congrArg Node.finalized (validateHead_with_blocks node version params) :)⟩

/-- The validation of an update keeps each known block that is not accepted as it was. -/
theorem validateHead_lookup {hash : Hash32} {b : KnownBlock}
    (h : node.blocks[hash]? = some b) (hb : b.validity.isAccepted = false) :
    (node.validateHead version params).blocks[hash]? = some b := by
  simp only [validateHead]
  split
  · exact validateChain_lookup h hb
  · exact h

/-- The validation of an update keeps each valid block of the node valid. -/
theorem validateHead_validPostState {hash : Hash32} {post : Execution.State.State}
    (h : node.validPostState hash = some post) :
    (node.validateHead version params).validPostState hash = some post := by
  simp only [validateHead]
  split
  · exact validateChain_validPostState h
  · exact h

/-! ## `engine_forkchoiceUpdated` -/

/-- An update gives the response of the method on the tree and the finalized block of the node.

The node is the one after the validation of the chain of the head.

The head is not one that the node still knows as accepted. -/
theorem forkchoiceUpdatedStep_answer (node : Node) (version : Nat) (params : Lean.Json)
    (h : (node.validateHead version params).headAccepted version params = false) :
    (node.forkchoiceUpdatedStep version params).1 = forkchoiceUpdatedResponse <$>
      forkchoiceUpdatedCall (node.validateHead version params).config
        (node.validateHead version params).transition version
        (node.validateHead version params).payloadTree (node.validateHead version params).finalized
        params := by
  simp only [forkchoiceUpdatedStep, h]
  rfl

/-- An update whose head the node still knows as accepted after validation is syncing.

It applies nothing. -/
theorem forkchoiceUpdatedStep_of_headAccepted (node : Node) (version : Nat) (params : Lean.Json)
    (h : (node.validateHead version params).headAccepted version params = true) :
    node.forkchoiceUpdatedStep version params =
      (.ok
          { payloadStatus := { status := .syncing, latestValidHash := none }
            payloadId := none },
        node.validateHead version params) := by
  simp [forkchoiceUpdatedStep, h]

/-- An update on a validated node gives the response of the method on its tree. -/
theorem forkchoiceUpdatedOnValidatedHead_answer (node : Node) (version : Nat) (params : Lean.Json) :
    (node.forkchoiceUpdatedOnValidatedHead version params).1 = forkchoiceUpdatedResponse <$>
      forkchoiceUpdatedCall node.config node.transition version node.payloadTree
          node.finalized params :=
  rfl

/-- An update that applies its head applies its forkchoice state, whatever its attributes give.
-/
theorem forkchoiceUpdatedOnValidatedHead_of_applied {state : ForkchoiceState}
    {attributes : Option Lean.Json}
    {status : PayloadStatus} {head : Hash32}
    (hParams : forkchoiceUpdatedParams version params = .ok (state, attributes))
    (hHead : Engine.forkchoiceUpdated node.transition node.payloadTree node.finalized state =
      .ok { payloadStatus := status, head := some head }) :
    (node.forkchoiceUpdatedOnValidatedHead version params).2 = node.applyForkchoice state := by
  simp [forkchoiceUpdatedOnValidatedHead, appliedForkchoiceState, hParams, hHead]

/-- An update that applies no head leaves the node as it was. -/
theorem forkchoiceUpdatedOnValidatedHead_of_not_applied
    (h : ∀ state attributes, forkchoiceUpdatedParams version params = .ok (state, attributes) →
      ∀ status head, Engine.forkchoiceUpdated node.transition node.payloadTree
          node.finalized state ≠
        .ok { payloadStatus := status, head := some head }) :
    (node.forkchoiceUpdatedOnValidatedHead version params).2 = node := by
  simp only [forkchoiceUpdatedOnValidatedHead, appliedForkchoiceState]
  split
  · rename_i state hs
    split at hs
    · rename_i st attributes hp
      split at hs
      · rename_i status head hf
        exact absurd hf (h st attributes hp status head)
      · cases hs
    · cases hs
  · rfl

/-- An update applies its forkchoice state when it applies its head, after the validation. -/
theorem forkchoiceUpdatedStep_of_applied {state : ForkchoiceState}
    {attributes : Option Lean.Json} {status : PayloadStatus} {head : Hash32}
    -- The head of the request is not one that the node still knows as accepted after it.
    (hNot : (node.validateHead version params).headAccepted version params = false)
    -- The parameters decode to the forkchoice state `state` and the attributes `attributes`.
    (hParams : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- The method on the validated node applies the head `head`.
    (hHead : Engine.forkchoiceUpdated (node.validateHead version params).transition
      (node.validateHead version params).payloadTree
          (node.validateHead version params).finalized state =
      .ok { payloadStatus := status, head := some head }) :
    -- The next node is the validated node with the forkchoice state `state` applied.
    (node.forkchoiceUpdatedStep version params).2 =
      (node.validateHead version params).applyForkchoice state := by
  simp only [forkchoiceUpdatedStep, hNot, Bool.false_eq_true, ↓reduceIte]
  exact forkchoiceUpdatedOnValidatedHead_of_applied hParams hHead

/-- An update to a head that the node knows as invalid is invalid, and applies nothing. -/
theorem forkchoiceUpdatedStep_of_invalid_head {state : ForkchoiceState}
    {attributes : Option Lean.Json} {b : KnownBlock}
    -- The parameters decode to the forkchoice state `state` and the attributes `attributes`.
    (hParams : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- The node knows the head of the request.
    (hb : node.blocks[state.headBlockHash]? = some b)
    -- The node knows that head as invalid.
    (hInvalid : b.validity = .invalid)
    -- The chain of the head passes the terminal block check.
    (hTerminal : chainPassesTerminalCheck node.transition
        (node.validateHead version params).payloadTree
      state.headBlockHash = true) :
    -- The status is invalid, with the head chain's latest valid block, or zero for proof of work.
    node.forkchoiceUpdatedStep version params =
      (.ok
          { payloadStatus :=
              { status := .invalid
                latestValidHash :=
                  latestValidHash (node.validateHead version params).payloadTree
                    state.headBlockHash }
            -- The response has no payload ID.
            payloadId := none },
        -- The next node is the validated node, with no forkchoice state applied.
        node.validateHead version params) := by
  have hb' := validateHead_lookup (version := version) (params := params) hb
    (by simp [hInvalid, Validity.isAccepted])
  have hNot : (node.validateHead version params).headAccepted version params = false := by
    simp [headAccepted, hParams, hb', hInvalid, Validity.isAccepted]
  have hTree : (node.validateHead version params).payloadTree[state.headBlockHash]? =
      some b.toKnownPayload := by
    rw [payloadTree_lookup, hb']
    rfl
  have hf := forkchoiceUpdated_of_invalid
    (finalized := (node.validateHead version params).finalized) hTree
    (by simp [KnownBlock.toKnownPayload, hInvalid, Validity.isValid]) hTerminal
  rw [← validateHead_transition node version params] at hf
  simp [forkchoiceUpdatedStep, hNot, forkchoiceUpdatedOnValidatedHead, appliedForkchoiceState,
      forkchoiceUpdatedCall, hParams, hf,
    bind, Except.bind, pure, Except.pure, forkchoiceUpdatedResponse, Functor.map, Except.map]

/-- An update either keeps the forkchoice state of the node, or makes a valid block its head.

So the node never applies a head that has not run and passed. -/
theorem forkchoiceUpdatedStep_head_valid (node : Node) (version : Nat) (params : Lean.Json) :
    (node.forkchoiceUpdatedStep version params).2.forkchoice = node.forkchoice ∨
      ∃ b, (node.forkchoiceUpdatedStep version params).2.blocks[
        (node.forkchoiceUpdatedStep version params).2.forkchoice.headBlockHash]? = some b ∧
        b.validity.isValid = true := by
  have hKeep := (validateHead_forkchoice node version params).1
  simp only [forkchoiceUpdatedStep]
  split
  · exact .inl hKeep
  · simp only [forkchoiceUpdatedOnValidatedHead, appliedForkchoiceState]
    split
    · rename_i state hs
      split at hs
      · rename_i st attributes hp
        split at hs
        · rename_i status head hf
          cases hs
          obtain ⟨rfl, p, hp', hv⟩ := valid_of_forkchoiceUpdated hf
          rw [payloadTree_lookup] at hp'
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hp'
          exact .inr ⟨b, hb, hv⟩
        · cases hs
      · cases hs
    · exact .inl hKeep

/-- An update whose validated head is held and not merely accepted does not answer syncing. -/
theorem forkchoiceUpdatedStep_ne_syncing_of_settled {state : ForkchoiceState}
    {attributes : Option Lean.Json} {b : KnownBlock} {response : ForkchoiceUpdatedResponse}
    -- The parameters of the update decode to the forkchoice state `state`.
    (hParams : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- After validation, the node holds the head as `b`.
    (hb : (node.validateHead version params).blocks[state.headBlockHash]? = some b)
    -- The head is valid or invalid, not waiting for execution.
    (hSettled : b.validity.isAccepted = false)
    -- The update answers the response `response`.
    (hAnswer : (node.forkchoiceUpdatedStep version params).1 = .ok response) :
    -- The status of the response is not syncing.
    response.payloadStatus.status ≠ .syncing := by
  have hNot : (node.validateHead version params).headAccepted version params = false := by
    simp [headAccepted, hParams, hb, hSettled]
  rw [forkchoiceUpdatedStep_answer _ _ _ hNot] at hAnswer
  cases hCall : forkchoiceUpdatedCall (node.validateHead version params).config
    (node.validateHead version params).transition version
    (node.validateHead version params).payloadTree (node.validateHead version params).finalized
    params with
  | error e => simp [hCall, Functor.map, Except.map] at hAnswer
  | ok r =>
    simp only [hCall, Functor.map, Except.map, Except.ok.injEq] at hAnswer
    subst hAnswer
    obtain ⟨state', _, st, hd, hp, hf, h1, -⟩ := forkchoiceUpdatedCall_ok_cases hCall
    rw [hParams] at hp
    cases hp
    rw [forkchoiceUpdatedResponse, h1, ne_eq, forkchoiceUpdated_syncing_iff hf,
      payloadTree_lookup, hb]
    simp

/-- A payload that a step answers valid is not syncing in the next update, with it as the head. -/
theorem forkchoiceUpdatedStep_ne_syncing_of_newPayloadStep {checked : CheckedBlock version}
    {hash : Hash32} {status : PayloadStatus} {reason : Option PayloadError} {next : Node}
    {version' : Nat} {params' : Lean.Json} {state : ForkchoiceState}
    {attributes : Option Lean.Json} {response : ForkchoiceUpdatedResponse}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The step on the payload answers the status `status` and gives the node `next`.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- That status is valid.
    (hValid : status.status = .valid)
    -- The parameters of the update decode to the forkchoice state `state`.
    (hParams : forkchoiceUpdatedParams version' params' = .ok (state, attributes))
    -- The head of that state is the payload.
    (hHead : state.headBlockHash = hash)
    -- The update on the node `next` answers the response `response`.
    (hAnswer : (next.forkchoiceUpdatedStep version' params').1 = .ok response) :
    -- The status of the response is not syncing.
    response.payloadStatus.status ≠ .syncing := by
  obtain ⟨-, post, hs⟩ := validPostState_of_newPayloadStep hCheck hHash h hValid
  have hs' := validateHead_validPostState (version := version') (params := params') hs
  obtain ⟨b, hb, hv⟩ := validPostState_eq_some_iff.mp hs'
  rw [← hHead] at hb
  exact forkchoiceUpdatedStep_ne_syncing_of_settled hParams hb
    (by simp [hv, Validity.isAccepted]) hAnswer

/-! ## `engine_getPayload` -/

/-- A request for a payload gives the answer of the method on the builds, and the node as it was.
-/
theorem getPayloadStep_eq (node : Node) (setup : TrustedSetup) (version : Nat) (id : PayloadId) :
    node.getPayloadStep setup version id =
      (getPayload node.config setup node.payloadStore version id, node) :=
  rfl

/-! ## Validation is idempotent -/

/-- The method on a chain whose checks pass never answers an invalid block hash. -/
theorem status_ne_invalidBlockHash_of_newPayloadOnChain {transition : TransitionConfiguration}
    {totalDifficulty : Nat} {chain : Execution.Blocks.BlockChain} {checked : CheckedBlock version}
    {status : PayloadStatus} {reason : Option PayloadError}
    {next : Option ImportedPayload}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The method on the chain answers the status `status`.
    (h : newPayloadOnChain transition totalDifficulty chain version params =
      .ok { payloadStatus := status, reason := reason, imported := next }) :
    -- That status is not an invalid block hash.
    status.status ≠ .invalidBlockHash := by
  unfold newPayloadOnChain at h
  simp only [hCheck, bind, Except.bind] at h
  repeat' split at h
  all_goals simp only [pure, Except.pure, Except.ok.injEq] at h
  all_goals obtain ⟨rfl, -, -⟩ := h
  all_goals simp

/-- A payload that the node knows as valid is valid again, with its own hash.

The node does not change. -/
theorem newPayloadStep_of_known_valid {checked : CheckedBlock version} {hash : Hash32}
    {b : KnownBlock} {post : Execution.State.State}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The node knows the payload as the block `b`.
    (hb : node.blocks[hash]? = some b)
    -- The node knows it as valid, with the state `post` after it.
    (hValid : b.validity = .valid post) :
    -- The status is valid, with the hash of the payload as latest valid hash, and no reason.
    node.newPayloadStep version params =
      (.ok { payloadStatus := { status := .valid, latestValidHash := some hash }, reason := none },
        -- The node does not change.
        node) := by
  obtain ⟨blk, pow, v⟩ := b
  simp only at hValid
  subst hValid
  simp [newPayloadStep, hCheck, hHash, hb]

/-- A payload that the node knows as invalid is invalid again.

Its latest valid hash is the latest valid block of its chain.

The node does not change. -/
theorem newPayloadStep_of_known_invalid {checked : CheckedBlock version} {hash : Hash32}
    {b : KnownBlock}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The node knows the payload as the block `b`.
    (hb : node.blocks[hash]? = some b)
    -- The node knows it as invalid.
    (hInvalid : b.validity = .invalid) :
    -- The status is invalid, with the latest valid block of the chain of the payload.
    node.newPayloadStep version params =
      (.ok
        { payloadStatus :=
            { status := .invalid, latestValidHash := latestValidHash node.payloadTree hash }
          reason := none },
        -- The node does not change.
        node) := by
  obtain ⟨blk, pow, v⟩ := b
  simp only at hInvalid
  subst hInvalid
  simp [newPayloadStep, hCheck, hHash, hb]

/-- A payload valid on the chain of the valid head, its parent, is valid on the node. -/
theorem newPayloadStep_valid_of_newPayloadOnChain {checked : CheckedBlock version}
    {hash : Hash32} {post : Execution.State.State}
    {added : Option ImportedPayload}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The node knows the parent as valid, with the state `post` after it.
    (hParent : node.validPostState checked.block.header.parentHash = some post)
    -- The parent is the head of the node.
    (hHead : checked.block.header.parentHash = node.forkchoice.headBlockHash)
    -- The node does not know the payload as invalid.
    (hKnown : ∀ b, node.blocks[hash]? = some b → b.validity ≠ .invalid)
    -- The method on the chain of the head answers valid, with the hash of the block.
    (hOn : newPayloadOnChain node.transition (node.totalDifficulty checked.block.header.parentHash)
      (node.chainAt checked.block.header.parentHash post) version params =
        .ok
          { payloadStatus :=
              { status := .valid, latestValidHash := checked.block.header.hash.toOption }
            reason := none
            imported := added }) :
    -- The step answers valid, with the hash of the payload as the latest valid hash.
    (node.newPayloadStep version params).1 =
      .ok
        { payloadStatus := { status := .valid, latestValidHash := some hash }
          reason := none } := by
  -- A payload that the node does not know as valid or invalid runs on the head, its parent.
  have run (hNew : ∀ b, node.blocks[hash]? = some b → b.validity.isAccepted = true) :
      (node.newPayloadStep version params).1 =
        .ok
          { payloadStatus := { status := .valid, latestValidHash := some hash }
            reason := none } := by
    rw [newPayloadStep_of_head hCheck hHash hNew hParent hHead, hOn]
    simp [hHash, Except.toOption, Functor.map, Except.map, NewPayloadOnChainAnswer.toAnswer]
  cases hb : node.blocks[hash]? with
  | none => exact run (by simp [hb])
  | some b =>
    obtain ⟨blk, pow, v⟩ := b
    cases v with
    -- A payload that the node knows as valid is valid again, with its own hash.
    | valid => rw [newPayloadStep_of_known_valid hCheck hHash hb rfl]
    | invalid => exact absurd rfl (hKnown _ hb)
    | accepted => exact run fun b e => by cases e.symm.trans hb; rfl

/-- The answer by the parent records only the payload, so it keeps every other known block. -/
theorem newPayloadOnParent_lookup {hash other : Hash32}
    {block : (fork : Fork) × Block fork Transaction}
    {b : KnownBlock}
    (hne : other ≠ hash) (h : node.blocks[other]? = some b) :
    (node.newPayloadOnParent hash block version params).2.blocks[other]? = some b := by
  simp only [newPayloadOnParent]
  split
  · split
    · rw [executeOn_lookup_of_ne _ _ _ _ _ hne, h]
    · rw [recordBlock_lookup_of_ne _ _ hne, h]
  · rw [recordBlock_lookup_of_ne _ _ hne, h]
  · rw [recordBlock_lookup_of_ne _ _ hne, h]
  · exact h

/-- A step of `engine_newPayload` keeps every known block that is not accepted as it was.

So a block known as valid stays valid, with the same state, and one known as invalid stays invalid.
-/
theorem newPayloadStep_lookup {other : Hash32} {b : KnownBlock}
    (h : node.blocks[other]? = some b) (hb : b.validity.isAccepted = false) :
    (node.newPayloadStep version params).2.blocks[other]? = some b := by
  cases hCheck : checkNewPayload node.config version params with
  | error e => simp [newPayloadStep, hCheck, h]
  | ok r =>
    cases r with
    | error q => simp [newPayloadStep, hCheck, h]
    | ok checked =>
      cases hHash : checked.block.header.hash with
      | error e => simp [newPayloadStep, hCheck, hHash, h]
      | ok hash =>
        by_cases hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true
        · rw [newPayloadStep_of_fresh hCheck hHash hFresh]
          -- The payload is new or accepted, and the block here is neither, so they differ.
          have hne : other ≠ hash := by
            rintro rfl
            rw [hFresh b h] at hb
            cases hb
          exact newPayloadOnParent_lookup hne h
        · simp only [Classical.not_forall] at hFresh
          obtain ⟨⟨blk, pow, v⟩, hk, hv⟩ := hFresh
          cases v with
          | valid post => rw [newPayloadStep_of_known_valid hCheck hHash hk rfl]; exact h
          | invalid => rw [newPayloadStep_of_known_invalid hCheck hHash hk rfl]; exact h
          | accepted v' p' => simp [Validity.isAccepted] at hv

/-- A step of `engine_forkchoiceUpdated` keeps every known block that is not accepted as it was.
-/
theorem forkchoiceUpdatedStep_lookup {other : Hash32} {b : KnownBlock}
    (h : node.blocks[other]? = some b) (hb : b.validity.isAccepted = false) :
    (node.forkchoiceUpdatedStep version params).2.blocks[other]? = some b := by
  have hv := validateHead_lookup (version := version) (params := params) h hb
  simp only [forkchoiceUpdatedStep]
  split
  · exact hv
  · simp only [forkchoiceUpdatedOnValidatedHead]
    split <;> exact hv

/-! ## Builds -/

/-- Storing a build keeps the known blocks, the configuration and the forkchoice state. -/
theorem storeBuild_keeps (node : Node) (builder : Builder) (version : Nat) (params : Lean.Json)
    (id : PayloadId) :
    (node.storeBuild builder version params id).blocks = node.blocks ∧
      (node.storeBuild builder version params id).config = node.config ∧
      (node.storeBuild builder version params id).forkchoice = node.forkchoice := by
  simp only [storeBuild]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- Storing a build either leaves the node unchanged or prepends one entry under the payload ID. -/
theorem storeBuild_eq_self_or_cons (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) (pid : PayloadId) :
    node.storeBuild builder version params pid = node ∨
    ∃ stored, node.storeBuild builder version params pid =
      { node with builds := (pid, stored) :: node.builds } := by
  simp only [storeBuild]
  repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- If the update that builds succeeds, it gives the response of the update before building. -/
theorem forkchoiceUpdatedBuildStep_answer {builder : Builder} {answer : ForkchoiceUpdatedResponse}
    (h : (node.forkchoiceUpdatedBuildStep builder version params).1 = .ok answer) :
    (node.forkchoiceUpdatedStep version params).1 = .ok answer := by
  simp only [forkchoiceUpdatedBuildStep] at h
  split at h
  · rename_i status id next step
    rw [step]
    split at h
    · exact h
    · contradiction
  · exact h

/-- An update that builds answers as the update, or `-32603` with no build under a fresh ID.

In that case the node is the node of the update. -/
theorem forkchoiceUpdatedBuildStep_fst_eq_or_internalError (builder : Builder) :
    -- The update that builds answers as the update before building.
    (node.forkchoiceUpdatedBuildStep builder version params).1 =
        (node.forkchoiceUpdatedStep version params).1 ∨
      -- Or it answers `-32603`, internal error, and keeps the node of the update.
      (node.forkchoiceUpdatedBuildStep builder version params).1 = .error .internalError ∧
        (node.forkchoiceUpdatedBuildStep builder version params).2 =
          (node.forkchoiceUpdatedStep version params).2 ∧
        -- The update answered an ID under which that node holds no build.
        ∃ status pid, (node.forkchoiceUpdatedStep version params).1 =
            .ok { payloadStatus := status, payloadId := some pid } ∧
          (node.forkchoiceUpdatedStep version params).2.payloadStore pid = none := by
  simp only [forkchoiceUpdatedBuildStep]
  split
  · rename_i status id next step
    rw [step]
    split
    · exact .inl rfl
    · rename_i missing
      rcases storeBuild_eq_self_or_cons next builder version params id with same | ⟨stored, cons⟩
      · rw [same] at missing ⊢
        exact .inr ⟨rfl, rfl, status, id, rfl, by simpa using missing⟩
      · simp [cons, payloadStore] at missing
  · exact .inl rfl

/-- Every ID returned by an update that builds has a stored build, even on a repeat request. -/
theorem exists_payloadStore_of_forkchoiceUpdatedBuildStep {builder : Builder}
    {status : PayloadStatus} {pid : PayloadId} {next : Node}
    (step : node.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, next)) :
    ∃ stored, next.payloadStore pid = some stored := by
  -- The update supplied this ID, so the build step checked the store under it.
  have update : node.forkchoiceUpdatedStep version params =
      (.ok { payloadStatus := status, payloadId := some pid },
        (node.forkchoiceUpdatedStep version params).2) :=
    Prod.ext (forkchoiceUpdatedBuildStep_answer (congrArg Prod.fst step)) rfl
  rw [forkchoiceUpdatedBuildStep, update] at step
  simp only [Prod.mk.injEq] at step
  obtain ⟨answer, rfl⟩ := step
  split at answer
  · rename_i held
    exact Option.isSome_iff_exists.mp held
  · contradiction

/-- An update that builds keeps what the update gives, apart from the builds. -/
theorem forkchoiceUpdatedBuildStep_keeps (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) :
    -- The known blocks are those that the update gives.
    (node.forkchoiceUpdatedBuildStep builder version params).2.blocks =
        (node.forkchoiceUpdatedStep version params).2.blocks ∧
      -- The configuration is the one that the update gives.
      (node.forkchoiceUpdatedBuildStep builder version params).2.config =
        (node.forkchoiceUpdatedStep version params).2.config ∧
      -- The forkchoice state is the one that the update gives.
      (node.forkchoiceUpdatedBuildStep builder version params).2.forkchoice =
        (node.forkchoiceUpdatedStep version params).2.forkchoice := by
  simp only [forkchoiceUpdatedBuildStep]
  split
  · rename_i status id next h
    rw [h]
    exact storeBuild_keeps _ _ _ _ _
  · exact ⟨rfl, rfl, rfl⟩

/-- Storing a build keeps the configuration of the transition. -/
theorem storeBuild_transition (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) (id : PayloadId) :
    (node.storeBuild builder version params id).transition = node.transition := by
  simp only [storeBuild]
  repeat' split
  all_goals rfl

/-- An update that builds keeps the configuration of the transition that the update gives. -/
theorem forkchoiceUpdatedBuildStep_transition (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) :
    (node.forkchoiceUpdatedBuildStep builder version params).2.transition =
      (node.forkchoiceUpdatedStep version params).2.transition := by
  simp only [forkchoiceUpdatedBuildStep]
  split
  · rename_i status id next h
    rw [h]
    exact storeBuild_transition _ _ _ _ _
  · rfl

/-- An update keeps the builds. -/
theorem forkchoiceUpdatedStep_builds (node : Node) (version : Nat) (params : Lean.Json) :
    (node.forkchoiceUpdatedStep version params).2.builds = node.builds := by
  have hv := congrArg Node.builds (validateHead_with_blocks node version params)
  simp only [forkchoiceUpdatedStep]
  split
  · exact hv
  · simp only [forkchoiceUpdatedOnValidatedHead]
    split <;> exact hv

/-- A stored build stays, so a second update with the same payload ID keeps it.

Step 6 of payload building asks that a build of the same attributes not restart. -/
theorem forkchoiceUpdatedBuildStep_payloadStore_of_some {builder : Builder} {id : PayloadId}
    {stored : StoredPayload} (h : node.payloadStore id = some stored) :
    (node.forkchoiceUpdatedBuildStep builder version params).2.payloadStore id = some stored := by
  have hs : (node.forkchoiceUpdatedStep version params).2.payloadStore id = some stored := by
    simp only [payloadStore, forkchoiceUpdatedStep_builds]
    exact h
  simp only [forkchoiceUpdatedBuildStep]
  split
  · rename_i status id' next hStep
    rw [hStep] at hs
    simp only [storeBuild]
    split
    · exact hs
    · by_cases hid : id = id'
      · subst hid
        rename_i hNone
        simp [payloadStore] at hs
        simp [hs] at hNone
      · have hb : (id == id') = false := by simp [hid]
        repeat' split
        all_goals first
          | exact hs
          | simp [payloadStore, List.lookup, hb] at hs ⊢; exact hs
  · rename_i hNot
    exact hs

/-- An update that answers a payload ID, with no build under it, stores the build of its request. -/
theorem payloadStore_of_forkchoiceUpdatedBuildStep {builder : Builder} {status : PayloadStatus}
    {pid : PayloadId} {next : Node} {stored : StoredPayload}
    -- The update that builds answers the payload ID `pid` and gives the node `next`.
    (hStep : node.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, next))
    -- The node held no build under that ID.
    (hNone : node.builds.lookup pid = none)
    -- The node `next` stores the build `stored` under that ID.
    (hStored : next.payloadStore pid = some stored) :
    -- The parameters decode to a forkchoice state and payload attributes.
    ∃ state j decoded post b, forkchoiceUpdatedParams version params = .ok (state, some j) ∧
      -- The version decodes the attributes as `decoded`.
      payloadAttributesOfVersion version j = .ok decoded ∧
      -- The node after the update knows the head of the request.
      (node.forkchoiceUpdatedStep version params).2.blocks[state.headBlockHash]? = some b ∧
      -- That head is valid, with the state `post` after it.
      b.validity = .valid post ∧
      -- The chain at the head ends with the head.
      ((node.forkchoiceUpdatedStep version params).2.chainAt state.headBlockHash
        post).recent.getLast? = some b.toRecentBlock ∧
      -- The build on that chain, with the attributes and the builder, gives the stored one.
      (buildPayloadOnChain ((node.forkchoiceUpdatedStep version params).2.chainAt
          state.headBlockHash post) version decoded (builder decoded).1 (builder decoded).2 =
            .ok ⟨stored.fork, stored.built⟩ ∨
        -- Or that build fails,
        (∃ e, buildPayloadOnChain ((node.forkchoiceUpdatedStep version params).2.chainAt
          state.headBlockHash post) version decoded (builder decoded).1 (builder decoded).2 =
            .error e) ∧
        -- and the build with the builder's choices and no transaction gives the stored one.
        buildPayloadOnChain ((node.forkchoiceUpdatedStep version params).2.chainAt
          state.headBlockHash post) version decoded (Builder.empty builder decoded).1 [] =
            .ok ⟨stored.fork, stored.built⟩) := by
  -- So the theorems on a build on a chain apply to the stored build.
  simp only [forkchoiceUpdatedBuildStep] at hStep
  split at hStep
  · rename_i status' pid' mid hMid
    split at hStep
    case isFalse => cases hStep
    simp only [Prod.mk.injEq, Except.ok.injEq, ForkchoiceUpdatedResponse.mk.injEq,
      Option.some.injEq] at hStep
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hStep
    rw [hMid]
    have hMidNone : mid.builds.lookup pid' = none := by
      rw [show mid = (node.forkchoiceUpdatedStep version params).2 by rw [hMid],
        forkchoiceUpdatedStep_builds]
      exact hNone
    simp only [storeBuild, hMidNone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      at hStored
    split at hStored
    · rename_i state j hp
      split at hStored
      · rename_i decoded post hd hpost
        obtain ⟨b, hbk, hv⟩ := validPostState_eq_some_iff.mp hpost
        split at hStored
        · rename_i fork built hb
          simp only [payloadStore, List.lookup, beq_self_eq_true, Option.some.injEq] at hStored
          subst hStored
          exact ⟨state, j, decoded, post, b, hp, hd, hbk, hv, recentTo_getLast? hbk, .inl hb⟩
        · rename_i e he
          split at hStored
          · rename_i fork built hb
            simp only [payloadStore, List.lookup, beq_self_eq_true, Option.some.injEq] at hStored
            subst hStored
            exact ⟨state, j, decoded, post, b, hp, hd, hbk, hv, recentTo_getLast? hbk,
              .inr ⟨⟨e, he⟩, hb⟩⟩
          · simp [payloadStore, hMidNone] at hStored
      · simp [payloadStore, hMidNone] at hStored
    · simp [payloadStore, hMidNone] at hStored
  · rename_i hNot
    exact absurd hStep (hNot _ _ _)

/-- The nodes that the steps reach from a node, by any sequence of calls.

Between two steps, a node may also adopt any custody set, so the nodes are more than calls reach.
-/
inductive Reachable (start : Node) : Node → Prop where
  /-- The node itself. -/
  | refl : Reachable start start
  /-- The node after a step of `engine_newPayload`. -/
  | newPayload {node : Node} (version : Nat) (params : Lean.Json) :
    Reachable start node → Reachable start (node.newPayloadStep version params).2
  /-- The node after a step of `engine_forkchoiceUpdated`. -/
  | forkchoiceUpdated {node : Node} (version : Nat) (params : Lean.Json) :
    Reachable start node → Reachable start (node.forkchoiceUpdatedStep version params).2
  /-- The node after a step of `engine_forkchoiceUpdated` that builds. -/
  | forkchoiceUpdatedBuild {node : Node} (builder : Builder) (version : Nat) (params : Lean.Json) :
    Reachable start node →
      Reachable start (node.forkchoiceUpdatedBuildStep builder version params).2
  /-- The node after a step of `engine_getPayload`. -/
  | getPayload {node : Node} (setup : TrustedSetup) (version : Nat) (id : PayloadId) :
    Reachable start node → Reachable start (node.getPayloadStep setup version id).2
  /-- The node after it adopts any custody columns, which the step of an update from version 4 does.

  The columns need not come from a request. -/
  | adoptCustody {node : Node} (columns : Option (Vector UInt8 16)) :
    Reachable start node → Reachable start (node.adoptCustody columns)

/-- Every node that the steps reach keeps each known block that is not accepted as it was. -/
theorem Reachable.lookup {start node : Node} {other : Hash32} {b : KnownBlock}
    (hr : Reachable start node) (h : start.blocks[other]? = some b)
    (hb : b.validity.isAccepted = false) : node.blocks[other]? = some b := by
  induction hr with
  | refl => exact h
  | newPayload version params _ ih => exact newPayloadStep_lookup ih hb
  | forkchoiceUpdated version params _ ih => exact forkchoiceUpdatedStep_lookup ih hb
  | forkchoiceUpdatedBuild builder version params _ ih =>
    rw [(forkchoiceUpdatedBuildStep_keeps _ _ _ _).1]
    exact forkchoiceUpdatedStep_lookup ih hb
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ih

/-- A step of `engine_newPayload` changes only the known blocks of the node. -/
theorem newPayloadStep_with_blocks (node : Node) (version : Nat) (params : Lean.Json) :
    { (node.newPayloadStep version params).2 with blocks := node.blocks } = node := by
  simp only [newPayloadStep]
  repeat' split
  all_goals first
    | rfl
    -- A payload that the node does not know as valid or invalid gets the answer of its parent.
    | simp only [newPayloadOnParent]
      repeat' split
      all_goals first | rfl | exact executeOn_with_blocks _ _ _ _ _ _

/-- A step of `engine_newPayload` keeps the configuration of the chain. -/
theorem newPayloadStep_config (node : Node) (version : Nat) (params : Lean.Json) :
    (node.newPayloadStep version params).2.config = node.config :=
  (congrArg Node.config (newPayloadStep_with_blocks node version params) :)

/-- A step of `engine_newPayload` keeps the builds. -/
theorem newPayloadStep_builds (node : Node) (version : Nat) (params : Lean.Json) :
    (node.newPayloadStep version params).2.builds = node.builds :=
  (congrArg Node.builds (newPayloadStep_with_blocks node version params) :)

/-- A step of `engine_newPayload` keeps the configuration of the transition. -/
theorem newPayloadStep_transition (node : Node) (version : Nat) (params : Lean.Json) :
    (node.newPayloadStep version params).2.transition = node.transition :=
  (congrArg Node.transition (newPayloadStep_with_blocks node version params) :)

/-- Validation keeps the configuration of the chain. -/
theorem validateChain_config (node : Node) (fuel : Nat) (hash : Hash32) :
    (node.validateChain fuel hash).config = node.config :=
  (congrArg Node.config (validateChain_with_blocks node fuel hash) :)

/-- A step of `engine_forkchoiceUpdated` keeps the configuration of the chain. -/
theorem forkchoiceUpdatedStep_config (node : Node) (version : Nat) (params : Lean.Json) :
    (node.forkchoiceUpdatedStep version params).2.config = node.config := by
  have hv := congrArg Node.config (validateHead_with_blocks node version params)
  simp only [forkchoiceUpdatedStep]
  split
  · exact hv
  · simp only [forkchoiceUpdatedOnValidatedHead]
    split <;> exact hv

/-- A step of `engine_forkchoiceUpdated` keeps the configuration of the transition. -/
theorem forkchoiceUpdatedStep_transition (node : Node) (version : Nat) (params : Lean.Json) :
    (node.forkchoiceUpdatedStep version params).2.transition = node.transition := by
  have hv := congrArg Node.transition (validateHead_with_blocks node version params)
  simp only [forkchoiceUpdatedStep]
  split
  · exact hv
  · simp only [forkchoiceUpdatedOnValidatedHead]
    split <;> exact hv

/-- Every node that the steps reach keeps the configuration of the chain. -/
theorem Reachable.config {start node : Node} (hr : Reachable start node) :
    node.config = start.config := by
  induction hr with
  | refl => rfl
  | newPayload version params _ ih => rw [newPayloadStep_config, ih]
  | forkchoiceUpdated version params _ ih => rw [forkchoiceUpdatedStep_config, ih]
  | forkchoiceUpdatedBuild builder version params _ ih =>
    rw [(forkchoiceUpdatedBuildStep_keeps _ _ _ _).2.1, forkchoiceUpdatedStep_config, ih]
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ih

/-- Every node that the steps reach keeps the configuration of the transition. -/
theorem Reachable.transition {start node : Node} (hr : Reachable start node) :
    node.transition = start.transition := by
  induction hr with
  | refl => rfl
  | newPayload version params _ ih => rw [newPayloadStep_transition, ih]
  | forkchoiceUpdated version params _ ih => rw [forkchoiceUpdatedStep_transition, ih]
  | forkchoiceUpdatedBuild builder version params _ ih =>
    rw [forkchoiceUpdatedBuildStep_transition, forkchoiceUpdatedStep_transition, ih]
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ih

/-- A build stored under a payload ID stays stored in every node that the steps reach. -/
theorem Reachable.payloadStore_of_some {start node : Node} {id : PayloadId}
    {stored : StoredPayload} (hr : Reachable start node) (h : start.payloadStore id = some stored) :
    node.payloadStore id = some stored := by
  induction hr with
  | refl => exact h
  | newPayload version params _ ih =>
    simpa only [payloadStore, newPayloadStep_builds] using ih
  | forkchoiceUpdated version params _ ih =>
    simpa only [payloadStore, forkchoiceUpdatedStep_builds] using ih
  | forkchoiceUpdatedBuild builder version params _ ih =>
    exact forkchoiceUpdatedBuildStep_payloadStore_of_some ih
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ih

/-- Two runs of steps, one after the other, form one run. -/
theorem Reachable.trans {start middle last : Node} (first : Reachable start middle)
    (second : Reachable middle last) : Reachable start last := by
  induction second with
  | refl => exact first
  | newPayload version params _ ih => exact ih.newPayload version params
  | forkchoiceUpdated version params _ ih => exact ih.forkchoiceUpdated version params
  | forkchoiceUpdatedBuild builder version params _ ih =>
    exact ih.forkchoiceUpdatedBuild builder version params
  | getPayload setup version id _ ih => exact ih.getPayload setup version id
  | adoptCustody columns _ ih => exact ih.adoptCustody columns

/-! ## The known hashes only grow -/

/-- Every hash that one map of known blocks holds, a later one holds too. -/
private def Grows (old new : ByHash KnownBlock) : Prop :=
  ∀ hash : Hash32, new[hash]? = none → old[hash]? = none

private theorem Grows.refl (m : ByHash KnownBlock) : Grows m m := fun _ => id

private theorem Grows.trans {a b c : ByHash KnownBlock} (hab : Grows a b) (hbc : Grows b c) :
    Grows a c := fun hash h => hab hash (hbc hash h)

/-- A map with one more block set holds every hash it held. -/
private theorem grows_insert (m : ByHash KnownBlock) (hash : Hash32) (b : KnownBlock) :
    Grows m (m.insert hash b) := by
  intro other h
  by_cases hne : other = hash
  · subst hne
    simp at h
  · rwa [ByHash.getElem?_insert_of_ne m b hne] at h

/-- A run keeps every known hash. -/
private theorem executeOn_grows (node : Node) (hash : Hash32)
    (block : (fork : Fork) × Block fork Transaction)
    (post : Execution.State.State) (version : Nat) (params : Lean.Json) :
    Grows node.blocks (node.executeOn hash block post version params).2.blocks := by
  simp only [executeOn]
  split
  · exact Grows.refl _
  · simp only [recordExecution]
    split
    · exact grows_insert _ _ _
    · split
      · exact grows_insert _ _ _
      · exact Grows.refl _

/-- The answer by the parent keeps every known hash. -/
private theorem newPayloadOnParent_grows (node : Node) (hash : Hash32)
    (block : (fork : Fork) × Block fork Transaction) (version : Nat) (params : Lean.Json) :
    Grows node.blocks (node.newPayloadOnParent hash block version params).2.blocks := by
  simp only [newPayloadOnParent]
  split
  · split
    · exact executeOn_grows _ _ _ _ _ _
    · exact grows_insert _ _ _
  · exact grows_insert _ _ _
  · exact grows_insert _ _ _
  · exact Grows.refl _

/-- A step of `engine_newPayload` keeps every known hash. -/
private theorem newPayloadStep_grows (node : Node) (version : Nat) (params : Lean.Json) :
    Grows node.blocks (node.newPayloadStep version params).2.blocks := by
  unfold newPayloadStep
  split
  · exact Grows.refl _
  · exact Grows.refl _
  · dsimp only
    split
    · exact Grows.refl _
    · split
      · exact Grows.refl _
      · exact Grows.refl _
      · exact newPayloadOnParent_grows _ _ _ _ _

/-- Validation keeps every known hash. -/
private theorem validateChain_grows (node : Node) (fuel : Nat) (hash : Hash32) :
    Grows node.blocks (node.validateChain fuel hash).blocks := by
  induction fuel generalizing node hash with
  | zero => exact Grows.refl _
  | succ fuel ih =>
    simp only [validateChain]
    split
    · rename_i block pow version params hb
      have h := ih node block.2.header.parentHash
      split
      · exact h.trans (executeOn_grows _ _ _ _ _ _)
      · exact h.trans (grows_insert _ _ _)
      · exact h
    · exact Grows.refl _

/-- A step of `engine_forkchoiceUpdated` keeps every known hash. -/
private theorem forkchoiceUpdatedStep_grows (node : Node) (version : Nat) (params : Lean.Json) :
    Grows node.blocks (node.forkchoiceUpdatedStep version params).2.blocks := by
  have hv : Grows node.blocks (node.validateHead version params).blocks := by
    simp only [validateHead]
    split
    · exact validateChain_grows _ _ _
    · exact Grows.refl _
  simp only [forkchoiceUpdatedStep]
  split
  · exact hv
  · simp only [forkchoiceUpdatedOnValidatedHead]
    split <;> exact hv

/-- Every node that the steps reach keeps every known hash. -/
private theorem Reachable.blocks_grow {start node : Node} (hr : Reachable start node) :
    Grows start.blocks node.blocks := by
  induction hr with
  | refl => exact Grows.refl _
  | newPayload version params _ ih => exact ih.trans (newPayloadStep_grows _ _ _)
  | forkchoiceUpdated version params _ ih =>
    exact ih.trans (forkchoiceUpdatedStep_grows _ _ _)
  | forkchoiceUpdatedBuild builder version params _ ih =>
    rw [(forkchoiceUpdatedBuildStep_keeps _ _ _ _).1]
    exact ih.trans (forkchoiceUpdatedStep_grows _ _ _)
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ih

/-- A hash missing from known blocks that hold every hash of a node is missing from that node. -/
private theorem lookup_eq_none_of_grows {later : Node} {hash : Hash32}
    (hs : Grows node.blocks later.blocks) (h : later.blocks[hash]? = none) :
    node.blocks[hash]? = none :=
  hs hash h

/-- A hash that a reached node does not know is unknown to the node it is reached from. -/
theorem Reachable.lookup_eq_none {start node : Node} {hash : Hash32} (hr : Reachable start node)
    (h : node.blocks[hash]? = none) : start.blocks[hash]? = none :=
  lookup_eq_none_of_grows hr.blocks_grow h

/-! ## A later node keeps the blocks that are not accepted -/

/-- A later node keeps the blocks that are not accepted, the known hashes and the configuration. -/
structure Keeps (node later : Node) : Prop where
  /-- Each known block that is not accepted stays as it was. -/
  lookup : ∀ {hash : Hash32} {b : KnownBlock}, node.blocks[hash]? = some b →
    b.validity.isAccepted = false → later.blocks[hash]? = some b
  /-- A hash that the later node does not know was not known before. -/
  lookup_eq_none : ∀ {hash : Hash32}, later.blocks[hash]? = none →
    node.blocks[hash]? = none
  /-- The configuration stays the same. -/
  config : later.config = node.config

/-- A node keeps its own blocks. -/
theorem Keeps.refl (node : Node) : Keeps node node :=
  ⟨fun h _ => h, fun h => h, rfl⟩

/-- Every node that the steps reach keeps the blocks. -/
theorem Reachable.keeps {later : Node} (hr : Reachable node later) : Keeps node later :=
  ⟨fun h hb => hr.lookup h hb, fun h => hr.lookup_eq_none h, hr.config⟩

/-- A later node keeps each valid block, with the same state after it. -/
theorem Keeps.validPostState {later : Node} {hash : Hash32} {s : Execution.State.State}
    (hk : Keeps node later) (h : node.validPostState hash = some s) :
    later.validPostState hash = some s := by
  obtain ⟨b, hb, hv⟩ := validPostState_eq_some_iff.mp h
  exact validPostState_eq_some_iff.mpr ⟨b, hk.lookup hb (by simp [hv, Validity.isAccepted]), hv⟩

/-- A payload known as valid in a node is valid in every node that the steps reach from it.

It keeps the same state after it. -/
theorem Reachable.validPostState {start node : Node} {hash : Hash32} {post : Execution.State.State}
    (hr : Reachable start node) (h : start.validPostState hash = some post) :
    node.validPostState hash = some post :=
  hr.keeps.validPostState h

/-- A payload known as invalid in a node is invalid in every node that the steps reach from it. -/
theorem Reachable.invalid {start node : Node} {hash : Hash32} {b : KnownBlock}
    (hr : Reachable start node) (h : start.blocks[hash]? = some b)
    (hInvalid : b.validity = .invalid) : node.blocks[hash]? = some b :=
  hr.lookup h (by simp [hInvalid, Validity.isAccepted])

/-! ## A payload sent again -/

/-- A payload that passes the checks and is answered invalid is then known as invalid. -/
theorem newPayloadStep_invalid_known {checked : CheckedBlock version} {hash : Hash32}
    {status : PayloadStatus} {reason : Option PayloadError} {next : Node}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The step on the payload answers the status `status` and gives the node `next`.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- That status is invalid.
    (hs : status.status = .invalid) :
    -- The node `next` knows the payload as invalid.
    ∃ b, next.blocks[hash]? = some b ∧ b.validity = .invalid := by
  by_cases hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true
  · rw [newPayloadStep_of_fresh hCheck hHash hFresh] at h
    simp only [newPayloadOnParent] at h
    split at h
    · split at h
      · simp only [executeOn] at h
        split at h
        · simp at h
        · rename_i answer hOn
          obtain ⟨st, re, nx⟩ := answer
          simp only [Prod.mk.injEq, Except.ok.injEq, NewPayloadOnChainAnswer.toAnswer,
            NewPayloadAnswer.mk.injEq] at h
          obtain ⟨⟨rfl, -⟩, rfl⟩ := h
          -- An invalid answer brings back no block, so the payload is recorded as invalid.
          cases nx with
          | some bp =>
            obtain ⟨blk, post⟩ := bp
            have := (valid_iff_of_newPayloadOnChain hOn).mpr ⟨_, _, rfl⟩
            rw [hs] at this
            cases this
          | none =>
            exact ⟨⟨⟨checked.fork, checked.block⟩, none, .invalid⟩,
              by simp [recordExecution, hs, recordBlock], rfl⟩
      · simp only [Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        cases hs
    · simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      cases hs
    · simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, rfl⟩ := h
      exact ⟨⟨⟨checked.fork, checked.block⟩, none, .invalid⟩, by simp [recordBlock], rfl⟩
    · simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      cases hs
  · simp only [Classical.not_forall] at hFresh
    obtain ⟨⟨blk, pow, v⟩, hk, hv⟩ := hFresh
    cases v with
    | valid post =>
      rw [newPayloadStep_of_known_valid hCheck hHash hk rfl] at h
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      cases hs
    | invalid =>
      rw [newPayloadStep_of_known_invalid hCheck hHash hk rfl] at h
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, -⟩, rfl⟩ := h
      exact ⟨_, hk, rfl⟩
    | accepted v' p' => simp [Validity.isAccepted] at hv

/-- A payload answered valid is valid again, with its own hash, in every node reached after.

The request is the same, and its checks pass.

The checks before execution read the whole request.

So another request for that block can fail them. -/
theorem newPayloadStep_valid_again {checked : CheckedBlock version} {hash : Hash32}
    {status : PayloadStatus} {reason : Option PayloadError} {next later : Node}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The step on the payload answers the status `status` and gives the node `next`.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- That status is valid.
    (hs : status.status = .valid)
    -- The steps reach `later` from `next`.
    (hr : Reachable next later) :
    -- The node `later` answers valid, with the hash of the payload, and no reason.
    later.newPayloadStep version params =
      (.ok { payloadStatus := { status := .valid, latestValidHash := some hash }, reason := none },
        -- The node does not change.
        later) := by
  obtain ⟨-, post, hp⟩ := validPostState_of_newPayloadStep hCheck hHash h hs
  obtain ⟨b, hb, hv⟩ := validPostState_eq_some_iff.mp (hr.validPostState hp)
  have hConfig : later.config = node.config := by
    rw [hr.config, show next = (node.newPayloadStep version params).2 by rw [h],
      newPayloadStep_config]
  exact newPayloadStep_of_known_valid (hConfig ▸ hCheck) hHash hb hv

/-- A payload answered invalid after its checks pass is invalid again in every node reached after.
-/
theorem newPayloadStep_invalid_again {checked : CheckedBlock version} {hash : Hash32}
    {status : PayloadStatus} {reason : Option PayloadError} {next later : Node}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The step on the payload answers the status `status` and gives the node `next`.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- That status is invalid.
    (hs : status.status = .invalid)
    -- The steps reach the node `later` from `next`.
    (hr : Reachable next later) :
    -- The same request on `later` is invalid, with the latest valid hash of its chain in `later`.
    later.newPayloadStep version params =
      (.ok
        { payloadStatus :=
            { status := .invalid, latestValidHash := latestValidHash later.payloadTree hash }
          reason := none },
        -- The node `later` stays as it is.
        later) := by
  obtain ⟨b, hb, hv⟩ := newPayloadStep_invalid_known hCheck hHash h hs
  have hConfig : later.config = node.config := by
    rw [hr.config, show next = (node.newPayloadStep version params).2 by rw [h],
      newPayloadStep_config]
  exact newPayloadStep_of_known_invalid (hConfig ▸ hCheck) hHash (hr.invalid hb hv) hv

/-- An invalid block hash comes from the checks before execution, and so from the request alone.

Any node with the same configuration gives the same answer. -/
theorem newPayloadStep_invalidBlockHash {status : PayloadStatus} {reason : Option PayloadError}
    {next : Node}
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    (hs : status.status = .invalidBlockHash) (other : Node) (hConfig : other.config = node.config) :
    (other.newPayloadStep version params).1 =
      .ok { payloadStatus := status, reason := reason } := by
  cases hCheck : checkNewPayload node.config version params with
  | error e => simp [newPayloadStep, hCheck] at h
  | ok r =>
    cases r with
    | error q =>
      obtain ⟨st, re⟩ := q
      rw [newPayloadStep_of_checkNewPayload_invalid hCheck] at h
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      rw [newPayloadStep_of_checkNewPayload_invalid (hConfig ▸ hCheck)]
    | ok checked =>
      exfalso
      cases hHash : checked.block.header.hash with
      | error e =>
        simp only [newPayloadStep, hCheck, hHash, Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        cases hs
      | ok hash =>
        by_cases hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true
        · rw [newPayloadStep_of_fresh hCheck hHash hFresh] at h
          simp only [newPayloadOnParent] at h
          split at h
          · split at h
            · simp only [executeOn] at h
              split at h
              · simp at h
              · rename_i answer hOn
                obtain ⟨st, re, nx⟩ := answer
                simp only [Prod.mk.injEq, Except.ok.injEq, NewPayloadOnChainAnswer.toAnswer,
                  NewPayloadAnswer.mk.injEq] at h
                obtain ⟨⟨rfl, -⟩, -⟩ := h
                exact status_ne_invalidBlockHash_of_newPayloadOnChain hCheck hOn hs
            · simp only [Prod.mk.injEq, Except.ok.injEq] at h
              obtain ⟨⟨rfl, -⟩, -⟩ := h
              cases hs
          · simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨⟨rfl, -⟩, -⟩ := h
            cases hs
          · simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨⟨rfl, -⟩, -⟩ := h
            cases hs
          · simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨⟨rfl, -⟩, -⟩ := h
            cases hs
        · simp only [Classical.not_forall] at hFresh
          obtain ⟨⟨blk, pow, v⟩, hk, hv⟩ := hFresh
          cases v with
          | valid post =>
            rw [newPayloadStep_of_known_valid hCheck hHash hk rfl] at h
            simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨⟨rfl, -⟩, -⟩ := h
            cases hs
          | invalid =>
            rw [newPayloadStep_of_known_invalid hCheck hHash hk rfl] at h
            simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨⟨rfl, -⟩, -⟩ := h
            cases hs
          | accepted v' p' => simp [Validity.isAccepted] at hv

end Node

end EthLib.Engine
