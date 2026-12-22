module

public import EthLib.Engine.Proofs.Node.Ancestry
public import EthLib.Engine.Proofs.Node.Proposal

/-!
# Proofs: delayed proposal retrieval and resubmission

Starting with an empty slot for a payload ID, any successful read fixes all later reads.

Resubmitting the payload after arbitrary intervening calls gives the verdict of the later node.
-/

public section

namespace EthLib.Engine.Node

open EthLib.Base EthLib.Engine
open EthLib.Cryptography.Kzg (TrustedSetup kzgCommitmentToVersionedHash)

/-- Storing a build either leaves the node unchanged or prepends one entry under the payload ID. -/
private theorem storeBuild_eq_self_or_cons (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) (pid : PayloadId) :
    node.storeBuild builder version params pid = node ∨
    ∃ stored, node.storeBuild builder version params pid =
      { node with builds := (pid, stored) :: node.builds } := by
  delta storeBuild
  by_cases present : (node.builds.lookup pid).isSome = true
  · rw [ite_eq_left present]
    exact .inl rfl
  rw [ite_eq_right present]
  cases forkchoiceUpdatedParams version params with
  | error _ => exact .inl rfl
  | ok pair =>
    obtain ⟨state, attrs⟩ := pair
    cases attrs with
    | none => exact .inl rfl
    | some j =>
      dsimp only
      cases payloadAttributesOfVersion version j with
      | error _ => exact .inl rfl
      | ok decoded =>
        cases node.validPostState state.headBlockHash with
        | none => exact .inl rfl
        | some post =>
          dsimp only
          cases buildPayloadOnChain (node.chainAt state.headBlockHash post) version decoded
              (builder decoded).1 (builder decoded).2 with
          | error _ => exact .inl rfl
          | ok entry =>
            obtain ⟨fork, result⟩ := entry
            exact .inr ⟨⟨fork, result, ⟨[], [], []⟩, false⟩, rfl⟩

/-- A build step either keeps the builds of the underlying update or prepends a returned ID. -/
private theorem forkchoiceUpdatedBuildStep_builds_cases
    -- Take any node, builder, version, and JSON parameters.
    (node : Node) (builder : Builder) (version : Nat) (params : Lean.Json) :
    -- Either the step leaves the updated node unchanged.
    (node.forkchoiceUpdatedBuildStep builder version params).2 =
      (node.forkchoiceUpdatedStep version params).2 ∨
    -- Or it returns a payload ID and prepends the stored build.
    ∃ (status : PayloadStatus) (pid : PayloadId) (stored : StoredPayload),
      (node.forkchoiceUpdatedBuildStep builder version params).1 =
        .ok { payloadStatus := status, payloadId := some pid } ∧
      (node.forkchoiceUpdatedBuildStep builder version params).2 =
        { (node.forkchoiceUpdatedStep version params).2 with
          builds := (pid, stored) :: (node.forkchoiceUpdatedStep version params).2.builds } := by
  delta forkchoiceUpdatedBuildStep
  cases node.forkchoiceUpdatedStep version params with
  | mk out next =>
    cases out with
    | error _ => exact .inl rfl
    | ok ans =>
      obtain ⟨status, ident⟩ := ans
      cases ident with
      | none => exact .inl rfl
      | some pid =>
        rcases storeBuild_eq_self_or_cons next builder version params pid with h | ⟨stored, h⟩
        · exact .inl h
        · exact .inr ⟨status, pid, stored, rfl, h⟩

/-- Reachability is transitive across consecutive node paths. -/
private theorem Reachable.trans {a b c : Node} (first : Reachable a b) (second : Reachable b c) :
    Reachable a c := by
  induction second with
  | refl => exact first
  | newPayload v p _ ih => exact ih.newPayload v p
  | forkchoiceUpdated v p _ ih => exact ih.forkchoiceUpdated v p
  | forkchoiceUpdatedBuild f v p _ ih => exact ih.forkchoiceUpdatedBuild f v p
  | getPayload s v i _ ih => exact ih.getPayload s v i
  | adoptCustody k _ ih => exact ih.adoptCustody k

/-- A new-payload step keeps both the build table and the transition configuration. -/
private theorem newPayloadStep_builds_transition (node : Node) (version : Nat)
    (params : Lean.Json) :
    (node.newPayloadStep version params).2.builds = node.builds ∧
    (node.newPayloadStep version params).2.transition = node.transition := by
  have step := newPayloadStep_with_blocks node version params
  have keep := congrArg Node.builds step
  have same := congrArg Node.transition step
  exact ⟨keep, same⟩

/-- A fork-choice update keeps the transition configuration. -/
private theorem forkchoiceUpdatedStep_transition (node : Node) (version : Nat)
    (params : Lean.Json) :
    (node.forkchoiceUpdatedStep version params).2.transition = node.transition := by
  have keep := validateHead_transition node version params
  delta forkchoiceUpdatedStep
  by_cases h : (node.validateHead version params).headAccepted version params = true
  · rw [ite_eq_left h]
    exact keep
  rw [ite_eq_right h]
  delta forkchoiceUpdatedOnValidatedHead
  cases (node.validateHead version params).appliedForkchoiceState version params <;> exact keep

/-- Reachable nodes keep the transition configuration of the starting node. -/
private theorem Reachable.transition_eq {a b : Node} (hr : Reachable a b) :
    b.transition = a.transition := by
  induction hr with
  | refl => rfl
  | newPayload v p _ ih => exact (newPayloadStep_builds_transition _ v p).2.trans ih
  | forkchoiceUpdated v p _ ih => exact (forkchoiceUpdatedStep_transition _ v p).trans ih
  | @forkchoiceUpdatedBuild n f v p _ ih =>
    have keep := (forkchoiceUpdatedStep_transition n v p).trans ih
    rcases forkchoiceUpdatedBuildStep_builds_cases n f v p with h | ⟨_, _, _, _, h⟩
    · rw [h, keep]
    · rw [h]
      exact keep
  | getPayload _ _ _ _ ih => exact ih
  | adoptCustody _ _ ih => exact ih

/-- Once a payload ID is stored, every later reachable node keeps the same entry. -/
private theorem Reachable.payloadStore_of_some {a b : Node} {pid : PayloadId}
    {saved : StoredPayload} (hr : Reachable a b) (hs : a.payloadStore pid = some saved) :
    b.payloadStore pid = some saved := by
  induction hr with
  | refl => exact hs
  | @newPayload n v p _ ih =>
    simpa only [payloadStore, (newPayloadStep_builds_transition n v p).1] using ih
  | forkchoiceUpdated v p _ ih =>
    simpa only [payloadStore, forkchoiceUpdatedStep_builds] using ih
  | forkchoiceUpdatedBuild _ _ _ _ ih => exact forkchoiceUpdatedBuildStep_payloadStore_of_some ih
  | getPayload _ _ _ _ ih => exact ih
  | adoptCustody _ _ ih => exact ih

/-- A build step that fills an empty payload slot returns that payload ID. -/
private theorem forkchoiceUpdatedBuildStep_created {node : Node} {builder : Builder}
    {version : Nat} {params : Lean.Json} {pid : PayloadId} {saved : StoredPayload}
    (empty : node.payloadStore pid = none)
    (filled : (node.forkchoiceUpdatedBuildStep builder version params).2.payloadStore pid =
      some saved) :
    ∃ status, (node.forkchoiceUpdatedBuildStep builder version params).1 =
      .ok { payloadStatus := status, payloadId := some pid } := by
  have h : (node.forkchoiceUpdatedStep version params).2.payloadStore pid = none := by
    simpa only [payloadStore, forkchoiceUpdatedStep_builds] using empty
  rcases forkchoiceUpdatedBuildStep_builds_cases node builder version params with
    same | ⟨status, ident, _, ans, put⟩
  · rw [same, h] at filled
    cases filled
  by_cases found : pid = ident
  · exact ⟨status, by rw [found, ans]⟩
  have skip : (pid == ident) = false := by simp [found]
  rw [put] at filled
  simp only [payloadStore, List.lookup, skip] at filled
  cases (h.symm.trans filled)

/-- A payload entry was created at some build step along a path from `start` to `last`. -/
private def CreatedAlong (start last : Node) (pid : PayloadId) (entry : StoredPayload) : Prop :=
  ∃ (prev fresh : Node) (builder : Builder) (version : Nat) (params : Lean.Json)
    (status : PayloadStatus),
    Reachable start prev ∧ prev.payloadStore pid = none ∧
    prev.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, fresh) ∧
    fresh.payloadStore pid = some entry ∧ Reachable fresh last

/-- Creation along a path persists to every later reachable node. -/
private theorem CreatedAlong.extend {a b c : Node} {pid : PayloadId} {saved : StoredPayload}
    (created : CreatedAlong a b pid saved) (hr : Reachable b c) : CreatedAlong a c pid saved := by
  obtain ⟨prev, fresh, builder, version, params, status, r1, miss, step, hit, r2⟩ := created
  exact ⟨prev, fresh, builder, version, params, status, r1, miss, step, hit, r2.trans hr⟩

/-- Any payload entry present after starting empty was created by a build step on the path. -/
private theorem createdAlong_of_none_of_some {a b : Node} {pid : PayloadId} {saved : StoredPayload}
    (hr : Reachable a b) (miss : a.payloadStore pid = none)
    (hit : b.payloadStore pid = some saved) :
    CreatedAlong a b pid saved := by
  induction hr with
  | refl => simp [miss] at hit
  | @newPayload n v p _ ih =>
    apply (ih (by
      simpa only [payloadStore, (newPayloadStep_builds_transition n v p).1] using hit)).extend
    exact Reachable.newPayload v p (.refl (start := n))
  | @forkchoiceUpdated n v p _ ih =>
    apply (ih (by simpa only [payloadStore, forkchoiceUpdatedStep_builds] using hit)).extend
    exact Reachable.forkchoiceUpdated v p (.refl (start := n))
  | @forkchoiceUpdatedBuild n f v p prev ih =>
    cases old : n.payloadStore pid with
    | some prior =>
      have keep := forkchoiceUpdatedBuildStep_payloadStore_of_some
        (builder := f) (version := v) (params := p) old
      obtain rfl := Option.some.inj (keep.symm.trans hit)
      exact (ih old).extend (.forkchoiceUpdatedBuild f v p .refl)
    | none =>
      obtain ⟨status, ans⟩ := forkchoiceUpdatedBuildStep_created old hit
      refine ⟨n, _, f, v, p, status, prev, old, ?_, hit, .refl⟩
      rw [← ans]
  | @getPayload n setup v i _ ih => exact ih hit
  | adoptCustody k _ ih => exact (ih hit).extend (.adoptCustody k .refl)

/-- A block hash is not yet settled as valid or invalid in `node`. -/
private def Unsettled (node : Node) (hash : Hash32) : Prop :=
  ∀ block, node.blocks[hash]? = some block → block.validity.isAccepted = true

/-- Being unsettled pulls back along reachability. -/
private theorem Unsettled.pullback {a b : Node} {hash : Hash32} (hr : Reachable a b)
    (unsettled : Unsettled b hash) : Unsettled a hash := by
  intro entry found
  cases test : entry.validity.isAccepted
  · exact (Bool.false_ne_true (test.symm.trans (unsettled entry (hr.lookup found test)))).elim
  · rfl

/-- JSON parameters for submitting a retrieved payload back to `engine_newPayload`. -/
@[expose] def proposalParams (response : GetPayloadResponse) (version : Nat) : Lean.Json :=
  newPayloadParamsJson version response.payload
    (if h : .glamsterdam ≤ response.stored.fork then
      some (response.stored.built.blockAccessList h,
        response.stored.built.block.header.slotNumber h)
    else none)
    (response.stored.bundle.commitments.map kzgCommitmentToVersionedHash)
    ((sinceValue response.stored.built.block.header.parentBeaconBlockRoot).getD 0)
    response.stored.built.requests

/-- Expected `engine_newPayload` verdict for a resubmitted proposal at a later node. -/
@[expose] def proposalVerdict (node : Node) (hash parent : Hash32) : NewPayloadAnswer :=
  let record := node.blocks[hash]?
  let fresh := record.all (·.validity.isAccepted)
  if record.any (·.validity.isValid) || (fresh && parent == node.forkchoice.headBlockHash) then
    { payloadStatus := { status := .valid, latestValidHash := some hash }, reason := none }
  else if fresh then
    { payloadStatus := { status := .accepted, latestValidHash := none }, reason := none }
  else
    { payloadStatus :=
        { status := .invalid, latestValidHash := latestValidHash node.payloadTree hash },
      reason := none }

/-- Replaying an unsettled valid payload at a later reachable node yields `proposalVerdict`. -/
private theorem newPayloadStep_replay_unsettled {a b : Node} {version : Nat} {params : Lean.Json}
    {checked : CheckedBlock version} {hash root : Hash32}
    -- The later node is reachable from `a`.
    (hr : Reachable a b)
    -- Every valid block in `a` descends from `root`.
    (parents : a.ValidParents root)
    -- The root stays absent in `b`.
    (cut : b.blocks[root]? = none)
    -- The payload parses as `checked`.
    (check : checkNewPayload a.config version params = .ok (.ok checked))
    -- The header hash of `checked` is `hash`.
    (key : checked.block.header.hash = .ok hash)
    -- The hash is not yet settled as valid or invalid in `b`.
    (unsettled : Unsettled b hash)
    -- The parent of `checked` was the head of `a`.
    (head : checked.block.header.parentHash = a.forkchoice.headBlockHash)
    {post : Execution.State.State}
    -- The parent had a valid post-state in `a`.
    (parent : a.validPostState checked.block.header.parentHash = some post)
    -- Submitting the payload at `a` answered `VALID`.
    (valid : (a.newPayloadStep version params).1 = .ok
      { payloadStatus := { status := .valid, latestValidHash := some hash }, reason := none }) :
    -- Submitting it at `b` gives the expected verdict.
    (b.newPayloadStep version params).1 =
      .ok (proposalVerdict b hash checked.block.header.parentHash) := by
  have now : checkNewPayload b.config version params = .ok (.ok checked) := by
    rw [hr.config, check]
  have fresh : (b.blocks[hash]?).all (·.validity.isAccepted) = true := by
    cases e : b.blocks[hash]? with
    | none => rfl
    | some recd => exact unsettled _ e
  have unseen : (b.blocks[hash]?).any (·.validity.isValid) = false := by
    cases e : b.blocks[hash]? with
    | none => rfl
    | some recd =>
      have h := unsettled _ e
      change recd.validity.isValid = false
      revert h
      cases recd.validity <;> intro h <;> first | rfl | cases h
  obtain ⟨block, old, ok⟩ := validPostState_eq_some_iff.mp parent
  have known := hr.lookup old (by rw [ok]; rfl)
  by_cases same : checked.block.header.parentHash = b.forkchoice.headBlockHash
  · rw [newPayloadStep_of_head now key unsettled (hr.validPostState parent) same]
    rw [newPayloadStep_of_head check key (unsettled.pullback hr) parent head] at valid
    have td : b.totalDifficulty checked.block.header.parentHash =
        a.totalDifficulty checked.block.header.parentHash := by
      simp only [totalDifficulty, old, known]
    rw [hr.transition_eq, td, hr.keeps.chainAt_eq parents cut parent post, valid]
    simp only [proposalVerdict, fresh, same, beq_self_eq_true, Bool.and_self, Bool.or_true,
      ite_true]
  · rw [newPayloadStep_of_not_head now key unsettled known (.inl ⟨post, ok, same⟩)]
    simp [proposalVerdict, fresh, unseen, same]

/-- Replaying a payload at a later reachable node yields `proposalVerdict` in all cases. -/
private theorem newPayloadStep_replay {a b : Node} {version : Nat} {params : Lean.Json}
    {checked : CheckedBlock version} {hash root : Hash32}
    -- The later node is reachable from `a`.
    (hr : Reachable a b)
    -- Every valid block in `a` descends from `root`.
    (parents : a.ValidParents root)
    -- The root stays absent in `b`.
    (cut : b.blocks[root]? = none)
    -- The payload parses as `checked`.
    (check : checkNewPayload a.config version params = .ok (.ok checked))
    -- The header hash of `checked` is `hash`.
    (key : checked.block.header.hash = .ok hash)
    -- Whenever `hash` is unsettled in `a`, it is valid on the head of `a`.
    (ready : Unsettled a hash →
      checked.block.header.parentHash = a.forkchoice.headBlockHash ∧
      (∃ post, a.validPostState checked.block.header.parentHash = some post) ∧
      (a.newPayloadStep version params).1 = .ok
        { payloadStatus := { status := .valid, latestValidHash := some hash }, reason := none }) :
    -- Submitting it at `b` gives the expected verdict.
    (b.newPayloadStep version params).1 =
      .ok (proposalVerdict b hash checked.block.header.parentHash) := by
  have now : checkNewPayload b.config version params = .ok (.ok checked) := by
    rw [hr.config, check]
  have run (u : Unsettled b hash) : (b.newPayloadStep version params).1 =
      .ok (proposalVerdict b hash checked.block.header.parentHash) := by
    obtain ⟨head, ⟨post, parent⟩, valid⟩ := ready (u.pullback hr)
    exact newPayloadStep_replay_unsettled hr parents cut check key u head parent valid
  cases found : b.blocks[hash]? with
  | none => exact run (by simp [Unsettled, found])
  | some known =>
    obtain ⟨_, _, validity⟩ := known
    cases validity with
    | valid state =>
      rw [newPayloadStep_of_known_valid now key found (post := state) rfl]
      delta proposalVerdict
      rw [found]
      rfl
    | invalid =>
      rw [newPayloadStep_of_known_invalid now key found rfl]
      delta proposalVerdict
      rw [found]
      rfl
    | accepted _ _ =>
      apply run
      intro block same
      rw [found] at same
      cases same
      rfl

/-- Resubmitting a newly built proposal at any later reachable node gives `proposalVerdict`. -/
private theorem newPayloadStep_of_created_delayed {a b c : Node} {builder : Builder}
    {version : Nat} {params : Lean.Json} {status : PayloadStatus} {pid : PayloadId} {root : Hash32}
    {setup : TrustedSetup} {getVersion sendVersion : Nat} {response : GetPayloadResponse}
    -- The starting node is consistent.
    (consistent : a.Consistent)
    -- Every valid block in `a` descends from `root`.
    (parents : a.ValidParents root)
    -- The payload slot starts empty at `a`.
    (empty : a.payloadStore pid = none)
    -- The build step creates the entry at `b`.
    (built : a.forkchoiceUpdatedBuildStep builder version params =
      (.ok { payloadStatus := status, payloadId := some pid }, b))
    -- Reading `pid` at `b` returns `response`.
    (got : (b.getPayloadStep setup getVersion pid).1 = .ok response)
    -- The chosen version accepts the fork of the built payload.
    (accepted : acceptsNewPayloadFork sendVersion response.stored.fork = true)
    -- Arbitrary node steps occur from `b` to `c`.
    (delay : Reachable b c)
    -- The root stays absent in `c`.
    (cut : c.blocks[root]? = none) :
    -- Resubmitting the proposal at `c` gives the expected verdict.
    (c.newPayloadStep sendVersion (proposalParams response sendVersion)).1 =
      .ok (proposalVerdict c response.payload.blockHash
        response.stored.built.block.header.parentHash) := by
  have step : Reachable a b := by
    have h := Reachable.forkchoiceUpdatedBuild builder version params (Reachable.refl (start := a))
    rwa [built] at h
  have served : Engine.getPayload b.config setup b.payloadStore getVersion pid = .ok response := got
  obtain ⟨stored, -, fork, -, -, pay, -, -⟩ := of_getPayload_eq_ok served
  obtain ⟨state, j, attrs, post, block, hp, _, fc, found, good, build⟩ :=
    build_of_forkchoiceUpdatedBuildStep built empty stored
  obtain ⟨_, _, _, _, _, _, run⟩ := buildPayload_of_buildPayloadOnChain build
  have paris : .paris ≤ response.stored.fork :=
    ((acceptsGetPayloadFork_eq_true_iff getVersion response.stored.fork).mp fork).2.2.1
  have ofBlock : ExecutionPayload.ofBlock paris response.stored.built.block =
      some response.payload := by
    simp only [payloadOfBlock, paris, dite_true] at pay
    exact (Option.filter_eq_some_iff.mp pay).1
  have round := toBlock_of_buildPayload run paris ofBlock
  have check := checkNewPayload_of_getPayload served round accepted
  have key := (ExecutionPayload.toBlock_shape round).1
  apply newPayloadStep_replay delay (step.validParents parents) cut check key
  intro u
  have noInvalid : ∀ entry, b.blocks[response.payload.blockHash]? = some entry →
      entry.validity ≠ .invalid := by
    intro entry h bad
    have current := u entry h
    rw [bad] at current
    cases current
  obtain ⟨_, _, _, _, args, _, _, parent, _, _, _, _, _, ans⟩ :=
    newPayloadStep_of_getPayloadStep consistent built empty got accepted noInvalid
  rw [hp] at args
  cases args
  refine ⟨parent.trans fc.symm, ⟨post, ?_⟩, ans⟩
  change b.validPostState response.stored.built.block.header.parentHash = _
  rw [parent]
  exact validPostState_eq_some_iff.mpr ⟨block, found, good⟩

/-- Once a proposal is read under a payload ID, every later reachable node answers the same. -/
theorem Reachable.getPayloadStep_eq
    -- Take two reachable nodes, a payload ID, and a successful read at the first node.
    {reader later : Node} {pid : PayloadId} {setup : TrustedSetup} {readVersion : Nat}
    {response : GetPayloadResponse}
    -- The later node is reachable from the reader.
    (delay : Reachable reader later)
    -- The reader returns a proposal under `pid`.
    (got : (reader.getPayloadStep setup readVersion pid).1 = .ok response)
    -- Take any setup and version queried at the later node.
    (laterSetup : TrustedSetup) (version : Nat) :
    -- The later node gives the same answer and stays unchanged.
    later.getPayloadStep laterSetup version pid =
      ((reader.getPayloadStep laterSetup version pid).1, later) := by
  have served : Engine.getPayload reader.config setup reader.payloadStore readVersion pid =
      .ok response := got
  have present := (of_getPayload_eq_ok served).1
  rw [Node.getPayloadStep_eq, Node.getPayloadStep_eq]
  congr 1
  delta Engine.getPayload
  rw [delay.config, delay.payloadStore_of_some present, present]

/-- Submitting a retrieved proposal at any later reachable node gives its expected verdict.

Resolved hashes keep their verdict; unresolved ones are valid on head or accepted off head. -/
theorem Reachable.newPayloadStep_of_getPayloadStep
    -- Take starting, reading, and later nodes along with the initial chain root and payload ID.
    {start reader later : Node} {root : Hash32} {pid : PayloadId}
    {setup : TrustedSetup} {readVersion sendVersion : Nat} {response : GetPayloadResponse}
    -- The starting node is consistent.
    (consistent : start.Consistent)
    -- Every valid block in the starting node descends from `root`.
    (parents : start.ValidParents root)
    -- The payload slot starts empty at `start`.
    (empty : start.payloadStore pid = none)
    -- Arbitrary node steps occur before reading the payload.
    (toReader : Reachable start reader)
    -- Arbitrary node steps occur between reading and resubmitting.
    (delay : Reachable reader later)
    -- Reading the payload ID at `reader` succeeds.
    (got : (reader.getPayloadStep setup readVersion pid).1 = .ok response)
    -- The initial chain root stays outside `later`.
    (cut : later.blocks[root]? = none)
    -- The resubmission version accepts the payload's fork.
    (accepted : acceptsNewPayloadFork sendVersion response.stored.fork = true) :
    -- Resubmitting the proposal parameters at `later` succeeds with the expected verdict.
    (later.newPayloadStep sendVersion (proposalParams response sendVersion)).1 =
      .ok (proposalVerdict later response.payload.blockHash
        response.stored.built.block.header.parentHash) := by
  have served : Engine.getPayload reader.config setup reader.payloadStore readVersion pid =
      .ok response := got
  have present := (of_getPayload_eq_ok served).1
  obtain ⟨prev, fresh, builder, version, args, status, first, miss, step, hit, toRead⟩ :=
    createdAlong_of_none_of_some toReader empty present
  have atBirth : (fresh.getPayloadStep setup readVersion pid).1 = .ok response := by
    have eq : (reader.getPayloadStep setup readVersion pid).1 =
        (fresh.getPayloadStep setup readVersion pid).1 := by
      rw [Node.getPayloadStep_eq, Node.getPayloadStep_eq]
      delta Engine.getPayload
      rw [toRead.config, toRead.payloadStore_of_some hit, hit]
    exact eq.symm.trans got
  exact newPayloadStep_of_created_delayed (first.consistent consistent)
    (first.validParents parents) miss step atBirth accepted (toRead.trans delay) cut

end EthLib.Engine.Node
