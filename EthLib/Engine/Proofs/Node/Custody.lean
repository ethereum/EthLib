module

public import EthLib.Engine.Proofs.Node

/-!
# Proofs: the custody set of an execution node

An update gives the node custody columns, which the node adopts apart from the update.

The response and the rest of the node are those of the update that builds.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks (Block)
open EthLib.Execution.Transactions (Transaction)

namespace Node

/-! ## Adoption -/

/-- Custody columns replace the custody set of a node, and change nothing else. -/
theorem adoptCustody_some (node : Node) (columns : Vector UInt8 16) :
    node.adoptCustody (some columns) = { node with custody := some columns } :=
  rfl

/-- No custody columns leave a node as it was. -/
theorem adoptCustody_none (node : Node) : node.adoptCustody none = node :=
  rfl

/-- The custody set that a node holds already leaves it as it was. -/
theorem adoptCustody_of_custody_eq {node : Node} {columns : Vector UInt8 16}
    (h : node.custody = some columns) : node.adoptCustody (some columns) = node := by
  rw [adoptCustody_some, ← h]

/-- After adoption, the custody set is the given columns, or the set before when none are given.
-/
theorem adoptCustody_custody (node : Node) (columns : Option (Vector UInt8 16)) :
    (node.adoptCustody columns).custody = columns.or node.custody :=
  rfl

/-! ## The steps of an update never read the custody set -/

/-- A node with another custody set has the same total difficulty of each block. -/
private theorem totalDifficulty_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (hash : Hash32) :
    ({ node with custody } : Node).totalDifficulty hash = node.totalDifficulty hash :=
  rfl

/-- A node with another custody set has the same chain at each block. -/
private theorem chainAt_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (hash : Hash32) (post : Execution.State.State) :
    ({ node with custody } : Node).chainAt hash post = node.chainAt hash post :=
  rfl

/-- A node with another custody set has the same state after each valid block. -/
private theorem validPostState_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (hash : Hash32) :
    ({ node with custody } : Node).validPostState hash = node.validPostState hash :=
  rfl

/-- Recording a run on a node with another custody set gives the same node, apart from that set.
-/
theorem recordExecution_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (hash : Hash32) (block : (fork : Fork) × Block fork Transaction) (status : PayloadStatus)
    (next : Option ImportedPayload) :
    ({ node with custody } : Node).recordExecution hash block status next =
      { node.recordExecution hash block status next with custody } := by
  simp only [recordExecution]
  split
  · rfl
  · split <;> rfl

/-- A run on a node with another custody set gives the same answer and node, apart from that set.
-/
theorem executeOn_with_custody (node : Node) (custody : Option (Vector UInt8 16)) (hash : Hash32)
    (block : (fork : Fork) × Block fork Transaction) (post : Execution.State.State)
    (version : Nat) (params : Lean.Json) :
    ({ node with custody } : Node).executeOn hash block post version params =
      ((node.executeOn hash block post version params).1,
        { (node.executeOn hash block post version params).2 with custody }) := by
  simp only [executeOn, totalDifficulty_with_custody, chainAt_with_custody]
  split
  · rfl
  · exact congrArg _ (recordExecution_with_custody _ _ _ _ _ _)

/-- Validation of a node with another custody set gives the same node, apart from that set. -/
theorem validateChain_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (fuel : Nat) (hash : Hash32) :
    ({ node with custody } : Node).validateChain fuel hash =
      { node.validateChain fuel hash with custody } := by
  induction fuel generalizing node hash with
  | zero => rfl
  | succ fuel ih =>
    simp only [validateChain]
    cases node.blocks[hash]? with
    | none => rfl
    | some b =>
      obtain ⟨block, pow, validity⟩ := b
      cases validity with
      | valid post => rfl
      | invalid => rfl
      | accepted version params =>
        -- The chain of the parent is validated first, with the custody set carried along.
        simp only [ih]
        cases (node.validateChain fuel block.2.header.parentHash).blocks[
            block.2.header.parentHash]? with
        | none => rfl
        | some p =>
          obtain ⟨_, _, parentValidity⟩ := p
          cases parentValidity with
          | valid post => exact congrArg Prod.snd (executeOn_with_custody _ _ _ _ _ _ _)
          | invalid => rfl
          | accepted _ _ => rfl

/-- Validating the head of an update on a node with another custody set gives the same node.

Only the custody set differs. -/
theorem validateHead_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (version : Nat) (params : Lean.Json) :
    ({ node with custody } : Node).validateHead version params =
      { node.validateHead version params with custody } := by
  simp only [validateHead]
  split
  · exact validateChain_with_custody _ _ _ _
  · rfl

/-- An update on a validated head of a node with another custody set gives the same answer.

Its node is the same too, apart from that set. -/
theorem forkchoiceUpdatedOnValidatedHead_with_custody (node : Node)
    (custody : Option (Vector UInt8 16)) (version : Nat) (params : Lean.Json) :
    ({ node with custody } : Node).forkchoiceUpdatedOnValidatedHead version params =
      ((node.forkchoiceUpdatedOnValidatedHead version params).1,
        { (node.forkchoiceUpdatedOnValidatedHead version params).2 with custody }) := by
  have hApplied : ({ node with custody } : Node).appliedForkchoiceState version params =
      node.appliedForkchoiceState version params := rfl
  simp only [forkchoiceUpdatedOnValidatedHead, hApplied]
  cases node.appliedForkchoiceState version params <;> rfl

/-- An update of a node with another custody set gives the same answer.

Its node is the same too, apart from that set. -/
theorem forkchoiceUpdatedStep_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (version : Nat) (params : Lean.Json) :
    ({ node with custody } : Node).forkchoiceUpdatedStep version params =
      ((node.forkchoiceUpdatedStep version params).1,
        { (node.forkchoiceUpdatedStep version params).2 with custody }) := by
  simp only [forkchoiceUpdatedStep, validateHead_with_custody]
  have hAccepted : ({ node.validateHead version params with custody } : Node).headAccepted
      version params = (node.validateHead version params).headAccepted version params := rfl
  rw [hAccepted]
  split
  · rfl
  · exact forkchoiceUpdatedOnValidatedHead_with_custody _ _ _ _

/-- Storing a build on a node with another custody set gives the same node, apart from that set.
-/
theorem storeBuild_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (builder : Builder) (version : Nat) (params : Lean.Json) (id : PayloadId) :
    ({ node with custody } : Node).storeBuild builder version params id =
      { node.storeBuild builder version params id with custody } := by
  simp only [storeBuild, chainAt_with_custody, validPostState_with_custody]
  repeat' split
  all_goals simp_all

/-- An update that builds on a node with another custody set gives the same answer.

Its node is the same too, apart from that set. -/
theorem forkchoiceUpdatedBuildStep_with_custody (node : Node) (custody : Option (Vector UInt8 16))
    (builder : Builder) (version : Nat) (params : Lean.Json) :
    ({ node with custody } : Node).forkchoiceUpdatedBuildStep builder version params =
      ((node.forkchoiceUpdatedBuildStep builder version params).1,
        { (node.forkchoiceUpdatedBuildStep builder version params).2 with custody }) := by
  simp only [forkchoiceUpdatedBuildStep, forkchoiceUpdatedStep_with_custody]
  generalize node.forkchoiceUpdatedStep version params = r
  obtain ⟨answer, next⟩ := r
  rcases answer with e | ⟨status, _ | id⟩
  · rfl
  · rfl
  · simp only [storeBuild_with_custody, payloadStore]
    rfl

/-- An update that builds keeps the custody set of the node. -/
theorem forkchoiceUpdatedBuildStep_custody (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) :
    (node.forkchoiceUpdatedBuildStep builder version params).2.custody = node.custody :=
  congrArg (fun r : _ × Node => r.2.custody)
    (forkchoiceUpdatedBuildStep_with_custody node node.custody builder version params)

/-! ## The step with the custody set -/

/-- The step with the custody set gives the answer and the node of the update that builds.

The node then holds the custody columns of the request, or the set before if it gives none. -/
theorem forkchoiceUpdatedCustodyStep_eq (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) :
    node.forkchoiceUpdatedCustodyStep builder version params =
      ((node.forkchoiceUpdatedBuildStep builder version params).1,
        { (node.forkchoiceUpdatedBuildStep builder version params).2 with
          custody := (forkchoiceUpdatedCustody version params).or node.custody }) := by
  have hKept := forkchoiceUpdatedBuildStep_custody node builder version params
  simp only [forkchoiceUpdatedCustodyStep]
  generalize node.forkchoiceUpdatedBuildStep builder version params = r at hKept ⊢
  obtain ⟨answer, next⟩ := r
  cases forkchoiceUpdatedCustody version params with
  | some columns => rfl
  -- No columns keep the set of the update, which is the set before.
  | none =>
    simp only [adoptCustody_none, Option.none_or]
    rw [← hKept]

/-- The known blocks after the step with the custody set are those of the validation of its head.
-/
theorem forkchoiceUpdatedCustodyStep_blocks (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) :
    (node.forkchoiceUpdatedCustodyStep builder version params).2.blocks =
      (node.validateHead version params).blocks := by
  rw [forkchoiceUpdatedCustodyStep_eq]
  refine (forkchoiceUpdatedBuildStep_keeps node builder version params).1.trans ?_
  -- Applying the forkchoice state after the validation leaves the known blocks as they are.
  simp only [forkchoiceUpdatedStep]
  split
  · rfl
  · simp only [forkchoiceUpdatedOnValidatedHead]
    split <;> rfl

/-- The step with the custody set keeps the configuration of the chain. -/
theorem forkchoiceUpdatedCustodyStep_config (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) :
    (node.forkchoiceUpdatedCustodyStep builder version params).2.config = node.config := by
  rw [forkchoiceUpdatedCustodyStep_eq]
  exact (forkchoiceUpdatedBuildStep_keeps node builder version params).2.1.trans
    (forkchoiceUpdatedStep_config node version params)

/-- The step with the custody set keeps the configuration of the transition. -/
theorem forkchoiceUpdatedCustodyStep_transition (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) :
    (node.forkchoiceUpdatedCustodyStep builder version params).2.transition = node.transition := by
  rw [forkchoiceUpdatedCustodyStep_eq]
  exact (forkchoiceUpdatedBuildStep_transition node builder version params).trans
    (forkchoiceUpdatedStep_transition node version params)

/-- A successful update with custody gives the response of the update before building. -/
theorem forkchoiceUpdatedCustodyStep_answer {node : Node} {builder : Builder} {version : Nat}
    {params : Lean.Json} {answer : ForkchoiceUpdatedResponse}
    (h : (node.forkchoiceUpdatedCustodyStep builder version params).1 = .ok answer) :
    (node.forkchoiceUpdatedStep version params).1 = .ok answer := by
  rw [forkchoiceUpdatedCustodyStep_eq] at h
  exact forkchoiceUpdatedBuildStep_answer h

/-- An update with custody columns holds a stored build under every ID that it returns. -/
theorem exists_payloadStore_of_forkchoiceUpdatedCustodyStep {node : Node} {builder : Builder}
    {version : Nat} {params : Lean.Json} {status : PayloadStatus} {pid : PayloadId} {next : Node}
    (step : node.forkchoiceUpdatedCustodyStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, next)) :
    ∃ stored, next.payloadStore pid = some stored := by
  rw [forkchoiceUpdatedCustodyStep_eq, Prod.mk.injEq] at step
  obtain ⟨answer, rfl⟩ := step
  exact exists_payloadStore_of_forkchoiceUpdatedBuildStep
    (next := (node.forkchoiceUpdatedBuildStep builder version params).2) (Prod.ext answer rfl)

/-- After the step, the node holds the custody columns of the request, or the set before.

That holds whatever the answer: valid, syncing, invalid, or an error of the update. -/
theorem forkchoiceUpdatedCustodyStep_custody (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) :
    (node.forkchoiceUpdatedCustodyStep builder version params).2.custody =
      (forkchoiceUpdatedCustody version params).or node.custody := by
  rw [forkchoiceUpdatedCustodyStep_eq]

/-- The step on a node with another custody set gives the same answer and the same node.

Only the custody set differs: it is that of the request, or the other set if the request gives none.
-/
theorem forkchoiceUpdatedCustodyStep_with_custody (node : Node)
    (custody : Option (Vector UInt8 16)) (builder : Builder) (version : Nat) (params : Lean.Json) :
    ({ node with custody } : Node).forkchoiceUpdatedCustodyStep builder version params =
      ((node.forkchoiceUpdatedCustodyStep builder version params).1,
        { (node.forkchoiceUpdatedCustodyStep builder version params).2 with
          custody := (forkchoiceUpdatedCustody version params).or custody }) := by
  rw [forkchoiceUpdatedCustodyStep_eq, forkchoiceUpdatedCustodyStep_eq,
    forkchoiceUpdatedBuildStep_with_custody]

/-- The answer of the step does not depend on the custody set of the node. -/
theorem forkchoiceUpdatedCustodyStep_answer_with_custody (node : Node)
    (custody : Option (Vector UInt8 16)) (builder : Builder) (version : Nat) (params : Lean.Json) :
    (({ node with custody } : Node).forkchoiceUpdatedCustodyStep builder version params).1 =
      (node.forkchoiceUpdatedCustodyStep builder version params).1 := by
  rw [forkchoiceUpdatedCustodyStep_with_custody]

/-- A request that gives custody columns leaves the node with them, whatever the answer. -/
theorem forkchoiceUpdatedCustodyStep_custody_of_some {node : Node} {builder : Builder}
    {version : Nat} {params : Lean.Json} {columns : Vector UInt8 16}
    (h : forkchoiceUpdatedCustody version params = some columns) :
    (node.forkchoiceUpdatedCustodyStep builder version params).2.custody = some columns := by
  rw [forkchoiceUpdatedCustodyStep_custody, h, Option.some_or]

/-- From version 4, a decoded update leaves the node with the custody columns of its third value. -/
theorem forkchoiceUpdatedCustodyStep_custody_of_decoded {node : Node} {builder : Builder}
    {version : Nat}
    -- The version is at least 4.
    (four : 4 ≤ version)
    {stateJson attributes custody : Lean.Json}
    {s : ForkchoiceState} {columns : Option (Vector UInt8 16)}
    -- The first value decodes as the forkchoice state `s`.
    (hs : forkchoiceStateOfJson stateJson = .ok s)
    -- The second value, the attributes, is `null` or an object.
    (ha : attributes = .null ∨ ∃ kvs, attributes = .obj kvs)
    -- The third value decodes as the custody columns `columns`, none for `null`.
    (decoded : custodyColumnsOfJson custody = .ok columns) :
    -- Whatever the answer, the node holds those columns, or keeps its set when there are none.
    (node.forkchoiceUpdatedCustodyStep builder version
        (.arr #[stateJson, attributes, custody])).2.custody = columns.or node.custody := by
  rw [forkchoiceUpdatedCustodyStep_custody, forkchoiceUpdatedCustody_of_decoded four hs ha decoded]

/-- A request that gives no custody columns makes the step that of the update that builds.

That covers `null`, a request before version 4, and parameters that do not decode. -/
theorem forkchoiceUpdatedCustodyStep_of_none {node : Node} {builder : Builder} {version : Nat}
    {params : Lean.Json} (h : forkchoiceUpdatedCustody version params = none) :
    node.forkchoiceUpdatedCustodyStep builder version params =
      node.forkchoiceUpdatedBuildStep builder version params := by
  rw [forkchoiceUpdatedCustodyStep_eq, h, Option.none_or,
    ← forkchoiceUpdatedBuildStep_custody node builder version params]

/-- A request that gives the custody set of the node makes the step that of the update that builds.
-/
theorem forkchoiceUpdatedCustodyStep_of_custody_eq {node : Node} {builder : Builder}
    {version : Nat} {params : Lean.Json}
    (h : forkchoiceUpdatedCustody version params = node.custody) :
    node.forkchoiceUpdatedCustodyStep builder version params =
      node.forkchoiceUpdatedBuildStep builder version params := by
  rw [forkchoiceUpdatedCustodyStep_eq, h, Option.or_self,
    ← forkchoiceUpdatedBuildStep_custody node builder version params]

/-- A request whose parameters do not decode makes the step that of the update that builds.

So the node keeps its custody set, as EthLib chooses for a request that is `-32602`. -/
theorem forkchoiceUpdatedCustodyStep_of_error {node : Node} {builder : Builder} {version : Nat}
    {params : Lean.Json} {e : EngineError} (h : forkchoiceUpdatedParams version params = .error e) :
    node.forkchoiceUpdatedCustodyStep builder version params =
      node.forkchoiceUpdatedBuildStep builder version params :=
  forkchoiceUpdatedCustodyStep_of_none (forkchoiceUpdatedCustody_of_error h)

/-- The step with the custody set keeps a node reachable from each start that reaches it.

So each invariant of the reachable nodes holds for the node that the export runs. -/
theorem Reachable.forkchoiceUpdatedCustody {start node : Node} (builder : Builder)
    (version : Nat) (params : Lean.Json) (hr : Reachable start node) :
    Reachable start (node.forkchoiceUpdatedCustodyStep builder version params).2 :=
  (hr.forkchoiceUpdatedBuild builder version params).adoptCustody _

end Node

end EthLib.Engine
