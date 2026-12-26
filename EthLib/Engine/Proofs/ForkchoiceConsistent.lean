module

public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Engine.PreparePayload
public import EthLib.Engine.Proofs.ConsensusRoute
public import EthLib.Engine.Proofs.Node
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Ghost
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ReqResp.EnvelopeServingReachable
import EthLib.Consensus.Proofs.ReqResp.ResponseReads
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.Payload
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Engine.Proofs.ForkchoiceUpdated
import EthLib.Engine.Proofs.PreparePayload

/-!
# Proofs: from Gloas, the forkchoice update of a proposer passes the state checks

A proposer names a head, a safe block and a finalized block, all from its own fork choice store.

The execution layer checks that the last two are on the chain of the head.

Take a run of the execution layer, and the payloads that the store verified.

Each of them admits a compatible step of the run, which runs the payload and answers `VALID`.

- The last node of the run then holds each of those payloads and its parent.
- The bids on the path from the head block to the safe or the finalized block link their payloads.
- So both hashes are on the chain of the head, when the execution layer holds the head.
-/

@[expose] public section

namespace EthLib.Engine.Node

open EthLib.Base

variable {preset : Consensus.Preset} {fork : Fork}

/-- One of the first `last` steps of a run can be a request with the payload, answered `VALID`.

The run lists the nodes only, so the step is one that the two nodes around it allow.

The node then did not know the payload as valid or invalid, so the step ran it.

An answer from the record of an earlier step does not count.

Neither does a forkchoice update that ran the payload. -/
def AnsweredValid (run : ℕ → Node) (last : ℕ) (payload : Consensus.ExecutionPayload preset fork) :
    Prop :=
  ∃ i < last, ∃ (request : Consensus.NewPayloadRequest preset fork) (params : Lean.Json)
    (answer : NewPayloadAnswer),
    -- The request carries the payload, in the version of the fork.
    request.executionPayload = payload ∧ newPayloadRequestJson request = some params ∧
    -- The node may know the payload as accepted, which it has not run.
    (∀ b, (run i).blocks[payload.blockHash]? = some b → b.validity.isAccepted = true) ∧
    -- The step answers `VALID`, and the run goes on from the node after it.
    (run i).newPayloadStep (newPayloadVersion fork) params = (.ok answer, run (i + 1)) ∧
    answer.payloadStatus.status = .valid

/-- A node holds each payload with a `VALID` answer in its run, on the parent that it names. -/
theorem AnsweredValid.held (bellatrix : .bellatrix ≤ fork) {run : ℕ → Node} {last : ℕ}
    -- The node goes from each step of the run to the next.
    (steps : ∀ i < last, Reachable (run i) (run (i + 1)))
    {payload : Consensus.ExecutionPayload preset fork}
    -- One of the steps can be a `VALID` answer to the payload.
    (answered : AnsweredValid run last payload) :
    -- The last node holds the payload, with its parent hash, and holds its parent.
    ∃ known parent, (run last).payloadTree[payload.blockHash]? = some known ∧
      known.parentHash = payload.parentHash ∧
      (run last).payloadTree[payload.parentHash]? = some parent := by
  obtain ⟨i, inside, request, params, answer, rfl, json, new, stepped, valid⟩ := answered
  have reached : Reachable (run (i + 1)) (run last) := by
    have from_ : ∀ j, i + 1 ≤ j → j ≤ last → Reachable (run (i + 1)) (run j) := by
      intro j le
      induction j, le using Nat.le_induction with
      | base => exact fun _ => .refl
      | succ j _ ih => exact fun high => (ih (by omega)).trans (steps j (by omega))
    exact from_ last inside le_rfl
  generalize run last = node at reached ⊢
  generalize run i = earlier at new stepped
  have step := congrArg Prod.fst stepped
  have after : (earlier.newPayloadStep (newPayloadVersion fork) params).2 = run (i + 1) :=
    congrArg Prod.snd stepped
  rw [← after] at reached
  replace step : (earlier.newPayloadStep (newPayloadVersion fork) params).1 = .ok answer := step
  cases check : checkNewPayload earlier.config (newPayloadVersion fork) params with
  | error e =>
    rw [newPayloadStep_of_checkNewPayload_error check] at step
    cases step
  | ok result =>
  cases result with
  | error failure =>
    obtain ⟨status, reason⟩ := failure
    rw [newPayloadStep_of_checkNewPayload_invalid check] at step
    cases step
    rcases (status_of_checkNewPayload check).2 with hs | ⟨hs, -⟩ <;> rw [hs] at valid <;>
      cases valid
  | ok checked =>
  obtain ⟨parentEq, hash⟩ := header_of_checkNewPayload bellatrix json check
  obtain ⟨-, post, known⟩ := validPostState_of_newPayloadStep
    (status := answer.payloadStatus) (reason := answer.reason) check hash (Prod.ext step rfl) valid
  obtain ⟨b, found, validity⟩ := validPostState_eq_some_iff.mp known
  -- The step ran the payload on its valid parent, and recorded it.
  have recorded : ∃ p : KnownBlock,
      earlier.blocks[checked.block.header.parentHash]? = some p ∧ p.validity.isAccepted = false ∧
        b.toRecentBlock.header.parentHash = checked.block.header.parentHash := by
    rw [newPayloadStep_of_fresh check hash new] at found step
    cases parentFound : earlier.blocks[checked.block.header.parentHash]? with
    | none =>
      simp only [newPayloadOnParent, parentFound, Except.ok.injEq] at step
      subst step
      cases valid
    | some p =>
      obtain ⟨full, pow, v⟩ := p
      cases v with
      | invalid | accepted =>
        simp only [newPayloadOnParent, parentFound, Except.ok.injEq] at step
        subst step
        cases valid
      | valid parentPost =>
        refine ⟨_, rfl, rfl, ?_⟩
        by_cases head : checked.block.header.parentHash = earlier.forkchoice.headBlockHash
        · simp only [newPayloadOnParent, parentFound, ite_eq_left_of_eq_true _ _ (eq_true head),
            executeOn] at found step
          split at step
          · cases step
          · rename_i onChain ran
            simp only [ran, recordExecution] at found
            split at found
            · simp only [recordBlock, Std.TreeMap.getElem?_insert_self, Option.some.injEq] at found
              subst found
              rfl
            · split at found
              · simp only [recordBlock, Std.TreeMap.getElem?_insert_self, Option.some.injEq]
                  at found
                subst found
                cases validity
              · have accepted := new _ found
                rw [validity] at accepted
                cases accepted
        · simp only [newPayloadOnParent, parentFound, head, ↓reduceIte, Except.ok.injEq] at step
          subst step
          cases valid
  obtain ⟨p, parentFound, settled, names⟩ := recorded
  have parentLater := newPayloadStep_lookup (version := newPayloadVersion fork) (params := params)
    parentFound settled
  refine ⟨b.toKnownPayload, p.toKnownPayload, ?_, names.trans parentEq, ?_⟩
  · rw [payloadTree_lookup, reached.lookup found (by simp [validity, Validity.isAccepted])]
    rfl
  · rw [payloadTree_lookup, ← parentEq, reached.lookup parentLater settled]
    rfl

end EthLib.Engine.Node

namespace EthLib.Engine

open EthLib.Base
open EthLib.Consensus

/-- A walk that meets a hash meets it within the size of the tree. -/
private theorem mem_chainOf_of_mem_ancestors {tree : PayloadTree} {fuel : Nat} {start hash : Hash32}
    (met : hash ∈ ancestors tree fuel start) : hash ∈ chainOf tree start := by
  classical
  have first : ∃ i, (ancestors tree fuel start)[i]? = some hash := List.getElem?_of_mem met
  obtain ⟨atPlace, earlier⟩ := And.intro (Nat.find_spec first) (@Nat.find_min _ _ first)
  generalize Nat.find first = place at atPlace earlier
  -- Two equal entries before the hash would repeat it before its first place.
  have shift : ∀ t a b, a < b → b + t ≤ place →
      (ancestors tree fuel start)[a]? = (ancestors tree fuel start)[b]? →
      (ancestors tree fuel start)[a + t]? = (ancestors tree fuel start)[b + t]? := by
    intro t
    induction t with
    | zero => exact fun _ _ _ _ same => same
    | succ t ih =>
      intro a b lt le same
      have prev := ih a b lt (by omega) same
      have inside : place < (ancestors tree fuel start).length :=
        (List.getElem?_eq_some_iff.mp atPlace).1
      obtain ⟨x, xAt⟩ : ∃ x, (ancestors tree fuel start)[a + t + 1]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, yAt⟩ : ∃ y, (ancestors tree fuel start)[b + t + 1]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, p, uAt, pFound, rfl⟩ := getElem?_succ_ancestors xAt
      obtain ⟨v, q, vAt, qFound, rfl⟩ := getElem?_succ_ancestors yAt
      rw [uAt, vAt, Option.some.injEq] at prev
      subst prev
      rw [pFound, Option.some.injEq] at qFound
      subst qFound
      exact xAt.trans yAt.symm
  have distinct : ((ancestors tree fuel start).take (place + 1)).Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro a b lt inside same
    rw [List.length_take] at inside
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at same
    have moved := shift (place - b) a b lt (by omega) same
    rw [show b + (place - b) = place by omega, atPlace] at moved
    exact earlier (by omega) moved
  -- So the walk to the hash has at most as many blocks as the tree.
  have short : place + 1 ≤ tree.size := by
    have inside := (List.getElem?_eq_some_iff.mp atPlace).1
    have := ByHash.length_le_size (m := tree) distinct fun h mem => by
      obtain ⟨p, found⟩ := lookup_of_mem_ancestors (List.mem_of_mem_take mem)
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [found])
    rw [List.length_take] at this
    omega
  unfold chainOf
  rcases Nat.le_total fuel tree.size with le | le
  · exact (ancestors_prefix_of_le tree start le).subset met
  · obtain ⟨rest, whole⟩ := ancestors_prefix_of_le tree start le
    rw [← whole] at atPlace
    by_cases inside : place < (ancestors tree tree.size start).length
    · rw [List.getElem?_append_left inside] at atPlace
      exact List.mem_of_getElem? atPlace
    · -- A walk that ends before its fuel is whole.
      have same := ancestors_eq_of_length_lt (tree := tree) (fuel := tree.size) (fuel' := fuel)
        (start := start) (by omega) (by omega)
      rw [same] at met
      exact met

/-- The chain of the parent of a held block is on the chain of that block. -/
private theorem mem_chainOf_of_parent {tree : PayloadTree} {top hash : Hash32} {p : KnownPayload}
    (held : tree[top]? = some p) (onParent : hash ∈ chainOf tree p.parentHash) :
    hash ∈ chainOf tree top := by
  refine mem_chainOf_of_mem_ancestors (fuel := tree.size + 1) ?_
  rw [ancestors, held]
  exact List.mem_cons_of_mem _ onParent

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- A block that the tree holds is on its own chain. -/
private theorem mem_chainOf_self {tree : PayloadTree} {hash : Hash32} {known : KnownPayload}
    (held : tree[hash]? = some known) : hash ∈ chainOf tree hash :=
  List.mem_of_mem_head? (chainOf_head held)

/-- From Gloas, a verified payload has the two hashes of the bid of its block. -/
private theorem hashes_of_verified (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {block : BeaconBlock preset fork} {envelope : ExecutionPayloadEnvelope preset fork}
    -- The store holds the block.
    (found : store.blocks[root]? = some block)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock)
    -- The store verified the payload of the block.
    (verified : (store.payloads gloas)[root]? = some envelope) :
    -- The payload has the block hash of the bid.
    envelope.payload.blockHash = (block.body.signedExecutionPayloadBid gloas).message.blockHash ∧
      -- It has the parent hash of the bid.
      envelope.payload.parentHash =
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  obtain ⟨-, held, heldFound, agrees⟩ := reachable.ofBlock_eq_ok_of_payload gloas verified
  rw [found, Option.some.injEq] at heldFound
  subst heldFound
  obtain ⟨_, -, same⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp (agrees other)
  exact ⟨congrArg ResponseEnvelope.blockHash same, congrArg ResponseEnvelope.parentHash same⟩

/-- The anchor block has no held parent at an earlier slot. -/
private theorem ne_anchor_of_parent (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {block parent : BeaconBlock preset fork} (found : store.blocks[root]? = some parent)
    (low : parent.slot < block.slot) : block ≠ anchorBlock := by
  rintro rfl
  exact UInt64.not_le.mpr low (reachable.anchorSlot_le anchorSlot found)

/-- From Gloas, the state of a block after the anchor block names the two hashes of its bid. -/
private theorem hashes_of_blockState (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block.
    (found : store.blocks[root]? = some block)
    -- It holds the state of the block.
    (stored : store.blockStates[root]? = some state)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock) :
    -- The latest bid of the state has the block hash of the bid of the block.
    (state.latestExecutionPayloadBid gloas).blockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash ∧
      -- The latest block hash of the state is the parent hash of that bid.
      state.latestBlockHash gloas =
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  have bid := reachable.blockState_latestBid found stored other gloas
  obtain ⟨post, postOk, -, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  obtain ⟨parent, checks, engine, signed, -, message, -, transitioned⟩ := produced other
  obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
  exact ⟨by rw [bid], by rw [latestBlockHash_processBlock gloas run.block.processedOk, bid]⟩

/-- From Gloas, the payload that a block builds on is on the chain of what a descendant builds on.

The two may also be one payload, which the tree need not hold. -/
private theorem parentBlockHash_mem_chainOf (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {tree : PayloadTree}
    -- The tree holds each verified payload on its parent.
    (held : ∀ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
      (store.payloads gloas)[root]? = some envelope →
        ∃ known parent, tree[envelope.payload.blockHash]? = some known ∧
          known.parentHash = envelope.payload.parentHash ∧
          tree[envelope.payload.parentHash]? = some parent)
    {root : Root} {block : BeaconBlock preset fork}
    -- The store holds the block at `root`.
    (found : store.blocks[root]? = some block)
    -- It is not the anchor block.
    (other : block ≠ anchorBlock) {top : Root} {topBlock : BeaconBlock preset fork}
    -- The store holds the block at `top`.
    (topFound : store.blocks[top]? = some topBlock)
    -- That block is the first one or descends from it.
    (descends : store.isAncestor { root := top } { root } = .ok true) :
    -- Both blocks build on one payload.
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (topBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∨
      -- Or the payload of the first is on the chain of that of the second.
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∈
        chainOf tree (topBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  induction rank : topBlock.slot.toNat using Nat.strong_induction_on generalizing top topBlock with
  | _ rank ih =>
  by_cases same : top = root
  · subst same
    rw [topFound, Option.some.injEq] at found
    exact .inl (by rw [found])
  obtain ⟨parent, parentFound, low, below⟩ :=
    Store.isAncestor_parentRoot_of_ne topFound descends same
  -- The anchor block has no held parent, so neither block is the anchor block.
  have topOther := ne_anchor_of_parent anchorSlot reachable parentFound low
  have parentOther : parent ≠ anchorBlock := by
    rintro rfl
    by_cases atRoot : topBlock.parentRoot = root
    · rw [atRoot, found, Option.some.injEq] at parentFound
      exact other parentFound
    · obtain ⟨_, held, lowest, -⟩ := Store.isAncestor_parentRoot_of_ne parentFound below atRoot
      exact ne_anchor_of_parent anchorSlot reachable held lowest rfl
  have lower := ih parent.slot.toNat (rank ▸ UInt64.lt_iff_toNat_lt.mp low) parentFound below rfl
  -- The bid builds on one of the two hashes of the bid of the parent.
  obtain ⟨_, -, -, produced⟩ := reachable.blockStatesFromParents topFound
  obtain ⟨pre, _, _, _, -, message, preFound, transitioned⟩ := produced topOther
  have hashes := hashes_of_blockState gloas reachable parentFound preFound parentOther
  have builds := Store.bidParentHash_of_stateTransition gloas ⟨.inr hashes.2, .inl hashes.1⟩
    transitioned
  rw [message] at builds
  rcases builds with full | empty
  · -- On a full parent, the store verified the payload of the parent, so the tree holds it.
    obtain known | ⟨parent', parentFound', verified⟩ :=
      reachable.anchor_or_parentVerified gloas top topBlock topFound
    · exact absurd known topOther
    rw [parentFound, Option.some.injEq] at parentFound'
    subst parentFound'
    have verified := verified ((Store.parentPayloadStatus_eq_full_iff gloas).mpr full)
    rw [Store.isPayloadVerified, Std.TreeMap.contains_eq_isSome_getElem?,
      Option.isSome_iff_exists] at verified
    obtain ⟨envelope, envelopeFound⟩ := verified
    obtain ⟨hash, parentHash⟩ := hashes_of_verified gloas reachable parentFound parentOther
      envelopeFound
    obtain ⟨known, base, knownFound, names, baseFound⟩ := held _ _ envelopeFound
    rw [hash] at knownFound
    rw [parentHash] at names baseFound
    refine .inr ?_
    rw [full]
    refine mem_chainOf_of_parent knownFound ?_
    rw [names]
    rcases lower with same | mem
    · rw [same]
      exact mem_chainOf_self baseFound
    · exact mem
  · rw [empty]
    exact lower

/-- From Gloas, the state checks of a forkchoice update never reject the update of a proposer.

The proposer prepares it from its own store.

Each payload that the store verified admits a step of the run that answers `VALID` to it.

The checks can still answer `SYNCING` or `INVALID`, and a request can fail before them. -/
theorem forkchoiceUpdated_ne_error_of_prepareExecutionPayloadGloas
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {run : ℕ → Node} {last : ℕ}
    -- The nodes of the run of the execution layer reach each other in order.
    (steps : ∀ i < last, (run i).Reachable (run (i + 1)))
    -- For each payload that the store verified, a step of that run can be its `VALID` answer.
    (answered : ∀ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
      (store.payloads gloas)[root]? = some envelope →
        Node.AnsweredValid run last envelope.payload)
    {head : ForkChoiceNode} {post state : BeaconState preset fork} {slot : Slot}
    -- The store holds the state of the head block.
    (stored : store.blockStates[head.root]? = some post)
    -- The state of the proposer is that state after the empty slots up to its slot.
    (advanced : processSlots config checks post slot = .ok state)
    {safeRoot : Root} {safe final : Hash32}
    -- The safe and the finalized block are the head block or ancestors of it.
    (below : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.isAncestor { root := head.root } { root } = .ok true)
    -- Neither block is the anchor block.
    (pastAnchor : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.blocks[root]? ≠ some anchorBlock)
    -- The safe hash is the one that the store reads for the safe block.
    (safeRead : store.executionBlockHashAt safeRoot (Nat.le_trans (by decide) gloas) = .ok safe)
    -- The finalized hash is that of the finalized block of the store.
    (finalRead : store.getFinalizedExecutionBlockHash (Nat.le_trans (by decide) gloas) = .ok final)
    {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer prepares `update`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe final
      feeRecipient targetGasLimit = .ok (update, attributes))
    {transition : TransitionConfiguration} {finalized : Option Hash32}
    -- If the known finalized block is a payload, neither hash of the update is zero.
    (nonzero : zeroAfterTransition (run last).payloadTree finalized update = false)
    (error : EngineError) :
    -- The checks of the update give no error.
    forkchoiceUpdated transition (run last).payloadTree finalized update ≠ .error error := by
  have held := fun root envelope found =>
    (answered root envelope found).held (Nat.le_trans (by decide) gloas) steps
  generalize (run last).payloadTree = tree at held nonzero ⊢
  obtain ⟨headBlock, headFound⟩ := reachable.known_of_blockState stored
  -- Take the safe or the finalized block: its hash is on the chain of the head of the update.
  obtain ⟨base, withdrawals, parented, rfl, rfl, -⟩ := prepareExecutionPayloadGloas_eq_ok prepared
  have kept := processSlots_latestBid advanced
  have onChain {root : Root} {block : BeaconBlock preset fork}
      (descends : store.isAncestor { root := head.root } { root } = .ok true)
      (found : store.blocks[root]? = some block) (other : block ≠ anchorBlock) :
      (tree[update.headBlockHash]?).isSome →
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∈
          chainOf tree update.headBlockHash := by
    intro headHeld
    -- A held anchor block has no held parent, so the head block is another block.
    have headOther : headBlock ≠ anchorBlock := by
      rintro rfl
      by_cases same : head.root = root
      · rw [same, found, Option.some.injEq] at headFound
        exact other headFound
      · obtain ⟨_, held, lowest, -⟩ := Store.isAncestor_parentRoot_of_ne headFound descends same
        exact ne_anchor_of_parent anchorSlot reachable held lowest rfl
    have bid := reachable.blockState_latestBid headFound stored headOther gloas
    have chain := parentBlockHash_mem_chainOf gloas reachable anchorSlot held found other headFound
      descends
    have whole {hash : Hash32} (heldHash : (tree[hash]?).isSome)
        (is : hash = (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) :
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∈
          chainOf tree hash := by
      subst is
      rcases chain with same | mem
      · obtain ⟨p, known⟩ := Option.isSome_iff_exists.mp heldHash
        rw [same]
        exact mem_chainOf_self known
      · exact mem
    rcases payloadParentGloas_eq_ok parented with
      ⟨-, headIs, envelope, envelopeFound, -⟩ | ⟨-, headIs, -⟩
    · obtain ⟨hash, parentHash⟩ := hashes_of_verified gloas reachable headFound headOther
        envelopeFound
      obtain ⟨known, parent, knownFound, names, parentFound⟩ := held _ _ envelopeFound
      rw [headIs, kept.2, bid, ← hash]
      refine mem_chainOf_of_parent knownFound ?_
      rw [names]
      exact whole (by simp [parentFound]) parentHash
    · refine whole headHeld ?_
      rw [headIs, kept.2, bid]
  have both : (tree[update.headBlockHash]?).isSome →
      zeroOrOnChainOf tree update.headBlockHash update.safeBlockHash = true ∧
        zeroOrOnChainOf tree update.headBlockHash update.finalizedBlockHash = true := by
    intro headHeld
    have one {root : Root} {hash : Hash32}
        (among : root ∈ [safeRoot, store.finalizedCheckpoint.root])
        (read : store.executionBlockHashAt root (Nat.le_trans (by decide) gloas) = .ok hash) :
        zeroOrOnChainOf tree update.headBlockHash hash = true := by
      obtain ⟨block, found⟩ := Store.held_of_isAncestor (below root among)
      simp only [Store.executionBlockHashAt, Store.block_ok_iff.mpr found, gloas, bind, Except.bind,
        pure, Except.pure, ↓reduceDIte, Except.ok.injEq] at read
      subst read
      have mem := onChain (below root among) found
        (fun same => pastAnchor root among (same ▸ found)) headHeld
      simp [zeroOrOnChainOf, onChainOf_eq, mem]
    exact ⟨one (by simp) safeRead, one (by simp) finalRead⟩
  intro failed
  obtain ⟨-, _, known, -, -, -, zero | off⟩ := forkchoiceUpdated_eq_error_iff.mp failed
  · rw [nonzero] at zero
    cases zero
  · exact off (both (by simp [known]))

/-- From Gloas, the state checks never reject the update of a proposer on the head that it selects.

The fork choice then gives the ancestry of the finalized block. -/
theorem forkchoiceUpdated_ne_error_of_getHead
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {run : ℕ → Node} {last : ℕ}
    -- The nodes of the run of the execution layer reach each other in order.
    (steps : ∀ i < last, (run i).Reachable (run (i + 1)))
    -- For each payload that the store verified, a step of that run can be its `VALID` answer.
    (answered : ∀ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
      (store.payloads gloas)[root]? = some envelope →
        Node.AnsweredValid run last envelope.payload)
    {head : ForkChoiceNode} {post state : BeaconState preset fork} {slot : Slot}
    -- The store holds the state of the head block.
    (stored : store.blockStates[head.root]? = some post)
    -- The state of the proposer is that state after the empty slots up to its slot.
    (advanced : processSlots config checks post slot = .ok state)
    {safeRoot : Root} {safe final : Hash32}
    -- The fork choice selects the head.
    (selected : store.getHead config = .ok head)
    -- Some leaf is viable.
    (viable : store.getFilteredNodeTree config ≠ .ok [])
    -- The safe block is the head block or an ancestor of it.
    (safeBelow : store.isAncestor { root := head.root } { root := safeRoot } = .ok true)
    -- Neither block is the anchor block.
    (pastAnchor : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.blocks[root]? ≠ some anchorBlock)
    -- The safe hash is the one that the store reads for the safe block.
    (safeRead : store.executionBlockHashAt safeRoot (Nat.le_trans (by decide) gloas) = .ok safe)
    -- The finalized hash is that of the finalized block of the store.
    (finalRead : store.getFinalizedExecutionBlockHash (Nat.le_trans (by decide) gloas) = .ok final)
    {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer prepares `update`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe final
      feeRecipient targetGasLimit = .ok (update, attributes))
    {transition : TransitionConfiguration} {finalized : Option Hash32}
    -- If the known finalized block is a payload, neither hash of the update is zero.
    (nonzero : zeroAfterTransition (run last).payloadTree finalized update = false)
    (error : EngineError) :
    -- The checks of the update give no error.
    forkchoiceUpdated transition (run last).payloadTree finalized update ≠ .error error := by
  refine forkchoiceUpdated_ne_error_of_prepareExecutionPayloadGloas reachable anchorSlot steps
    answered stored advanced (fun root among => ?_) pastAnchor safeRead finalRead prepared
    nonzero error
  rcases List.mem_pair.mp among with rfl | rfl
  · exact safeBelow
  refine Store.isAncestor_finalized_of_getHead selected viable fun genesis => ?_
  -- Finality at the genesis epoch is the anchor checkpoint.
  obtain ⟨-, hashed⟩ := reachable.finalized_eq_anchor_of_epoch_le (by
    rw [genesis]
    exact UInt64.zero_le)
  obtain ⟨root, hashed', known⟩ := reachable.anchor_known
  rw [hashed, Except.ok.injEq] at hashed'
  exact pastAnchor _ among (hashed' ▸ known)

end EthLib.Engine
