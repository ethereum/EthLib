module

public import EthLib.Engine.Proofs.Node.Accepted
public import EthLib.Engine.Proofs.WithdrawalHistory
import all EthLib.Engine.Proofs.WithdrawalHistory
import EthLib.Engine.Proofs.Node.ConsensusStep

/-!
# Proofs: deferred execution of the selected Gloas payloads

The node answers each [submission][submit] with `ACCEPTED` or a fresh `VALID`.

A valid [update][update] for the closing hash gives the transitions of the withdrawal ledger.

With intervening calls, it holds unless an accepted block collides with its replacement.

[submit]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_newpayloadv5
[update]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_forkchoiceupdatedv4
-/

@[expose] public section

namespace EthLib.Engine

open Base Consensus Execution.Blocks

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {parents : List (VerifiedParent preset config checks)} {before pending node : Node}

/-- Consecutive calls to the node, one accepted request per envelope in order. -/
inductive AcceptedSubmissions :
    Node → List (VerifiedParent preset config checks) → Node → Prop where
  /-- An empty list leaves the node unchanged. -/
  | nil {n} : AcceptedSubmissions n [] n
  /-- Submit the envelope with the commitments of its bid and continue from the resulting node. -/
  | cons {n next final parent rest params answer}
      (json : ∃ bound, newPayloadRequestJson (parent.signed.message.newPayloadRequest
        (parent.post.latestExecutionPayloadBid (by decide)).blobKzgCommitments.data bound) =
          some params)
      (step : n.newPayloadStep (newPayloadVersion .glamsterdam) params = (.ok answer, next))
      (accepted : answer.payloadStatus.status = .accepted)
      (tail : AcceptedSubmissions next rest final) :
      AcceptedSubmissions n (parent :: rest) final

/-- An accepted answer records the full block of this request, even at an accepted hash. -/
private theorem VerifiedParent.record_of_accepted
    -- The envelope, parameters and answer.
    {parent : VerifiedParent preset config checks} {params : Lean.Json} {answer : NewPayloadAnswer}
    -- The parameters encode the selected envelope's request.
    (json : ∃ bound, newPayloadRequestJson (parent.signed.message.newPayloadRequest
      (parent.post.latestExecutionPayloadBid (by decide)).blobKzgCommitments.data bound) =
        some params)
    -- This call returns the answer and the next node.
    (step : before.newPayloadStep (newPayloadVersion .glamsterdam) params = (.ok answer, node))
    -- The answer reports acceptance.
    (accepted : answer.payloadStatus.status = .accepted) :
    -- The only write is under the submitted hash.
    ∃ b, node = before.recordBlock parent.signed.message.payload.blockHash b ∧
      -- This block awaits validation.
      b.validity.isAccepted = true ∧
      -- Its body is the one in the ledger.
      ∀ block, parent.Executed block → b.full = ⟨.glamsterdam, block⟩ := by
  obtain ⟨⟨status, latest⟩, reason⟩ := answer
  obtain ⟨noHash, noReason⟩ := Node.newPayloadStep_accepted step accepted
  cases accepted
  cases noHash
  cases noReason
  cases check : checkNewPayload before.config (newPayloadVersion .glamsterdam) params with
  | error e =>
    rw [Node.newPayloadStep_of_checkNewPayload_error check] at step
    cases step
  | ok result =>
  cases result with
  | error failure =>
    obtain ⟨st, why⟩ := failure
    rw [Node.newPayloadStep_of_checkNewPayload_invalid check] at step
    cases step
  | ok checked =>
  obtain ⟨bound, encoded⟩ := json
  obtain ⟨-, hash⟩ := header_of_checkNewPayload (by decide) encoded check
  -- A settled entry would have returned its own status.
  have fresh : ∀ b, before.blocks[parent.signed.message.payload.blockHash]? = some b →
      b.validity.isAccepted = true := by
    rintro ⟨full, pow, v⟩ held
    cases v with
    | accepted => rfl
    | valid post =>
      rw [Node.newPayloadStep_of_known_valid check hash held (post := post) rfl] at step
      cases step
    | invalid =>
      rw [Node.newPayloadStep_of_known_invalid check hash held rfl] at step
      cases step
  obtain ⟨_, held, off⟩ :=
    (Node.newPayloadStep_accepted_iff check hash fresh).mp (congrArg Prod.fst step)
  rw [Node.newPayloadStep_of_not_head check hash fresh held off] at step
  cases step
  exact ⟨_, rfl, rfl, fun _ paid => parent.checked_eq paid ⟨bound, encoded⟩ check⟩

/-- Later submissions keep every block whose hash they do not reuse, still accepted. -/
private theorem AcceptedSubmissions.stored
    -- The node accepted each envelope in turn.
    (calls : AcceptedSubmissions before parents pending) :
    -- The calls reach the node before the update.
    Node.Reachable before pending ∧
      -- Every other entry stays the same.
      (∀ x ∉ parents.map (fun p => p.signed.message.payload.blockHash),
        pending.blocks[x]? = before.blocks[x]?) ∧
      -- A submitted hash that no later call reuses still holds the accepted block of its envelope.
      ∀ pre p post, parents = pre ++ p :: post →
        p.signed.message.payload.blockHash ∉ post.map (·.signed.message.payload.blockHash) →
        ∃ b, pending.blocks[p.signed.message.payload.blockHash]? = some b ∧
          b.validity.isAccepted = true ∧
          ∀ block, p.Executed block → b.full = ⟨.glamsterdam, block⟩ := by
  induction calls with
  | nil => exact ⟨.refl, fun _ _ => rfl, fun pre _ _ split => by cases pre <;> cases split⟩
  | @cons n next final parent rest params answer json step accepted tail ih =>
    obtain ⟨reached, unchanged, stored⟩ := ih
    obtain ⟨b, wrote, waiting, same⟩ := parent.record_of_accepted json step accepted
    have called := Node.Reachable.newPayload (newPayloadVersion .glamsterdam) params
      (Node.Reachable.refl (start := n))
    rw [step] at called
    refine ⟨called.trans reached, ?_, ?_⟩
    · intro x outside
      simp only [List.map_cons, List.mem_cons, not_or] at outside
      rw [unchanged x outside.2, wrote, Node.recordBlock_lookup_of_ne _ _ outside.1]
    · intro pre p post split fresh
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at split
        obtain ⟨rfl, rfl⟩ := split
        refine ⟨b, ?_, waiting, same⟩
        rw [unchanged _ fresh, wrote]
        simp only [Node.recordBlock, Std.TreeMap.getElem?_insert_self]
      | cons first pre =>
        simp only [List.cons_append, List.cons.injEq] at split
        exact stored pre p post split.2 fresh

variable {builder : Node.Builder} {version : Nat} {params : Lean.Json}

/-- The update keeps the exact submitted full block of a hash that no later call reuses. -/
theorem AcceptedSubmissions.full_of_update
    -- The envelopes before, at and after the one of interest.
    {pre post : List (VerifiedParent preset config checks)}
    {parent : VerifiedParent preset config checks}
    -- The node accepted the envelopes in order.
    (calls : AcceptedSubmissions before (pre ++ parent :: post) pending)
    -- No later call reuses its hash, since a call with another block would replace this one.
    (fresh : parent.signed.message.payload.blockHash ∉
      post.map (·.signed.message.payload.blockHash))
    -- Any reply, including a method error.
    {reply : Except EngineError ForkchoiceUpdatedResponse}
    -- An update of any version follows the last submission; Gloas calls version 4.
    (step : pending.forkchoiceUpdatedCustodyStep builder version params = (reply, node))
    -- Its execution block in the ledger.
    {block : Block .glamsterdam Execution.Transactions.Transaction} (paid : parent.Executed block) :
    -- That full block remains under the submitted hash.
    (node.blocks[parent.signed.message.payload.blockHash]?).map KnownBlock.full =
      some ⟨.glamsterdam, block⟩ := by
  obtain ⟨_, held, -, same⟩ := calls.stored.2.2 pre parent post rfl fresh
  rw [Node.full_of_forkchoiceUpdatedCustodyStep step, held, Option.map_some, same _ paid]

/-- Each member of the first list has a partner in the second. -/
private theorem exists_of_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, R x y
  | _, _, .nil, _, mem => absurd mem List.not_mem_nil
  | _, _, .cons r rest, _, mem => by
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨y, found, related⟩ := exists_of_forall₂ rest later
      exact ⟨y, List.mem_cons_of_mem _ found, related⟩

/-- Along transitions of held blocks, every block is numbered above the block at the start. -/
private theorem Node.Consecutive.number_lt {opening closing : Hash32}
    {blocks : List (Block .glamsterdam Execution.Transactions.Transaction)}
    -- The blocks run in order from the opening hash.
    (chain : node.Consecutive opening blocks closing)
    -- The node holds each of these blocks under its hash.
    (held : ∀ b ∈ blocks, ∃ h, b.header.hash = .ok h ∧
      (node.blocks[h]?).map KnownBlock.full = some ⟨.glamsterdam, b⟩)
    -- The block at the opening hash.
    {k : KnownBlock} (base : node.blocks[opening]? = some k) :
    -- Each block has a larger number.
    ∀ b ∈ blocks, k.full.2.header.number < b.header.number := by
  induction chain generalizing k with
  | nil => simp
  | @cons parent pre block hash post rest closing known extendsParent named passed recorded tail
      ih =>
    -- Execution checks that the number is one above that of the parent in the chain.
    obtain ⟨_, checked, -⟩ := stateTransition_eq_ok passed
    obtain ⟨r, lastBlock, number, -⟩ := checkBlock_link checked
    have lastHeld : (node.recentTo parent).getLast? = some r := lastBlock
    rw [Node.recentTo_getLast? base, Option.some.injEq] at lastHeld
    subst r
    have above : k.full.2.header.number < block.header.number := by
      have same : k.toRecentBlock.header.number = k.full.2.header.number := rfl
      omega
    obtain ⟨h, named', stored⟩ := held block List.mem_cons_self
    rw [named, Except.ok.injEq] at named'
    subst h
    obtain ⟨k', found, full⟩ := Option.map_eq_some_iff.mp stored
    have later := ih (fun b mem => held b (List.mem_cons_of_mem _ mem)) found
    intro b mem
    rcases List.mem_cons.mp mem with rfl | inside
    · exact above
    · have higher := later b inside
      rw [full] at higher
      exact Nat.lt_trans above higher

variable {first last post : BeaconState preset .glamsterdam}
  {run : Run config checks { fork := .glamsterdam, state := first }
    { fork := .glamsterdam, state := last }}

/-- A valid state at the tip suffices for any linked suffix of accepted requests. -/
private theorem AcceptedSubmissions.consecutive
    -- The two ends of this part of the ledger.
    {opening tip : Hash32}
    -- Each request names the preceding payload or the opening hash as parent.
    (links : parents.map (·.signed.message.payload.parentHash) ++ [tip] =
      opening :: parents.map (·.signed.message.payload.blockHash))
    {blocks : List (Block .glamsterdam Execution.Transactions.Transaction)}
    -- The ledger supplies a block for each envelope in that order.
    (paid : List.Forall₂ VerifiedParent.Executed parents blocks)
    -- The execution anchor and its initial state.
    {chainConfig : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial : Execution.State.State} {total : Nat} {start : Node}
    -- The starting node holds the anchor.
    (made : Node.ofAnchor chainConfig transition anchor initial total = some start)
    -- The steps reach the node of the first submission, so each accepted request decodes.
    (prior : Node.Reachable start before)
    -- Each request gives an accepted answer, with no other calls in between.
    (calls : AcceptedSubmissions before parents pending)
    -- The reply can be any result of the update.
    {reply : Except EngineError ForkchoiceUpdatedResponse}
    -- The update immediately follows the accepted calls.
    (step : pending.forkchoiceUpdatedCustodyStep builder version params = (reply, node))
    -- The state after the last block.
    {closingState : Execution.State.State}
    -- The resulting node holds that state at the tip.
    (closing : node.validPostState tip = some closingState) :
    -- The blocks run on the stored states between the two hashes.
    node.Consecutive opening blocks tip := by
  obtain ⟨reached, -, stored⟩ := calls.stored
  clear calls
  -- Work backwards from the state at the tip, keeping each block held.
  suffices (∃ pre, node.validPostState opening = some pre) ∧
      node.Consecutive opening blocks tip ∧
      ∀ b ∈ blocks, ∃ h, b.header.hash = .ok h ∧
        (node.blocks[h]?).map KnownBlock.full = some ⟨.glamsterdam, b⟩ from this.2.1
  induction paid generalizing opening with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at links
    subst opening
    exact ⟨⟨closingState, closing⟩, .nil, by simp⟩
  | @cons parent block parents blocks paid rest ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at links
    obtain ⟨rfl, links⟩ := links
    obtain ⟨⟨after, recorded⟩, tail, heldTail⟩ :=
      ih links (fun pre p post split => stored (parent :: pre) p post (by rw [split]; rfl))
    obtain ⟨_, _, -, built⟩ := paid.1
    obtain ⟨extendsParent, named⟩ := header_of_payloadBlock built
    -- No later envelope reuses this hash: the later blocks have larger numbers than its block.
    have fresh : parent.signed.message.payload.blockHash ∉
        parents.map (·.signed.message.payload.blockHash) := by
      intro reused
      obtain ⟨q, mem, same⟩ := List.mem_map.mp reused
      obtain ⟨b', mem', paid'⟩ := exists_of_forall₂ rest mem
      obtain ⟨_, _, -, built'⟩ := paid'.1
      obtain ⟨-, named'⟩ := header_of_payloadBlock built'
      obtain ⟨h, named'', stored'⟩ := heldTail b' mem'
      rw [named', Except.ok.injEq] at named''
      subst h
      obtain ⟨k, found, full⟩ := Option.map_eq_some_iff.mp stored'
      rw [same] at found
      have higher := tail.number_lt heldTail found b' mem'
      rw [full] at higher
      exact Nat.lt_irrefl _ higher
    obtain ⟨b, held, accepted, same⟩ := stored [] parent parents rfl fresh
    have heldHere : (node.blocks[parent.signed.message.payload.blockHash]?).map KnownBlock.full =
        some ⟨.glamsterdam, block⟩ := by
      rw [Node.full_of_forkchoiceUpdatedCustodyStep step, held, Option.map_some, same block paid]
    -- The state needed by the tail is exactly the result of this accepted block.
    obtain ⟨pre, known, ran⟩ :=
      Node.stateTransition_of_forkchoiceUpdatedCustodyStep made (prior.trans reached) held
        accepted step recorded
    rw [same block paid] at known ran
    simp only [extendsParent] at known ran
    refine ⟨⟨pre, known⟩, .cons known extendsParent named ran recorded tail, ?_⟩
    intro b' mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, named, heldHere⟩
    · exact heldTail b' later

/-- One valid update to the closing hash gives consecutive execution of all accepted payloads. -/
theorem VerifiedParents.consecutive_of_accepted
    -- The run selects these envelopes.
    (selected : VerifiedParents run post parents)
    {blocks : List (Block .glamsterdam Execution.Transactions.Transaction)}
    -- The ledger supplies a block for each envelope in that order.
    (paid : List.Forall₂ VerifiedParent.Executed parents blocks)
    -- The execution anchor and its initial state.
    {chainConfig : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial : Execution.State.State} {total : Nat} {start : Node}
    -- The starting node holds the anchor.
    (made : Node.ofAnchor chainConfig transition anchor initial total = some start)
    -- The steps reach the node of the first submission, so each accepted request decodes.
    (prior : Node.Reachable start before)
    -- Each request gives an accepted answer, with no other calls in between.
    (calls : AcceptedSubmissions before parents pending)
    -- The forkchoice state and optional payload attributes.
    {state : ForkchoiceState} {attributes : Option Lean.Json}
    -- The update decodes to that state.
    (decoded : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- Its head is the last selected hash, or the opening hash for an empty ledger.
    (head : state.headBlockHash = last.latestBlockHash (by decide))
    -- The response of the successful update.
    {answer : ForkchoiceUpdatedResponse}
    -- An update of any version immediately follows the submissions; Gloas calls version 4.
    (step : pending.forkchoiceUpdatedCustodyStep builder version params = (.ok answer, node))
    -- The answer reports a valid payload.
    (valid : answer.payloadStatus.status = .valid) :
    -- The exact ledger blocks run on the recorded states from the opening to the closing hash.
    node.Consecutive (first.latestBlockHash (by decide)) blocks
      (last.latestBlockHash (by decide)) := by
  obtain ⟨_, closing⟩ := Node.validPostState_of_forkchoiceUpdatedCustodyStep decoded step valid
  rw [head] at closing
  exact calls.consecutive selected.parent_hashes paid made prior step closing

/-- The node answers each selected envelope in order with `ACCEPTED` or a fresh `VALID`. -/
inductive MixedSubmissions :
    Node → List (VerifiedParent preset config checks) → Node → Prop where
  /-- An empty list leaves the node unchanged. -/
  | nil {n} : MixedSubmissions n [] n
  /-- Only a valid answer needs evidence that the node knew the hash at most as accepted. -/
  | cons {n next final parent rest params answer}
      (json : ∃ bound, newPayloadRequestJson (parent.signed.message.newPayloadRequest
        (parent.post.latestExecutionPayloadBid (by decide)).blobKzgCommitments.data bound) =
          some params)
      (step : n.newPayloadStep (newPayloadVersion .glamsterdam) params = (.ok answer, next))
      (status : answer.payloadStatus.status = .accepted ∨
        answer.payloadStatus.status = .valid ∧
          ∀ b, n.blocks[parent.signed.message.payload.blockHash]? = some b →
            b.validity.isAccepted = true)
      (tail : MixedSubmissions next rest final) :
      MixedSubmissions n (parent :: rest) final

/-- A valid update links blocks that ran on submission with those that ran during the update. -/
theorem VerifiedParents.consecutive_of_mixed
    -- The run selects these envelopes.
    (selected : VerifiedParents run post parents)
    {blocks : List (Block .glamsterdam Execution.Transactions.Transaction)}
    -- The ledger supplies a block for each envelope in that order.
    (paid : List.Forall₂ VerifiedParent.Executed parents blocks)
    -- The execution anchor and its initial state.
    {chainConfig : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial : Execution.State.State} {total : Nat} {start : Node}
    -- The starting node holds the anchor.
    (made : Node.ofAnchor chainConfig transition anchor initial total = some start)
    -- The steps reach the node of the first submission from the anchor.
    (prior : Node.Reachable start before)
    -- Assumed: the final node knows no block under the parent hash of the anchor (no hash cycle).
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The node answers consecutive submissions in ledger order with `ACCEPTED` or a fresh `VALID`.
    (calls : MixedSubmissions before parents pending)
    -- The forkchoice state and optional payload attributes.
    {state : ForkchoiceState} {attributes : Option Lean.Json}
    -- The update decodes to that state.
    (decoded : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- Its head is the last selected hash, or the opening hash for an empty ledger.
    (head : state.headBlockHash = last.latestBlockHash (by decide))
    -- The response of the successful update.
    {answer : ForkchoiceUpdatedResponse}
    -- An update of any version immediately follows the submissions; Gloas calls version 4.
    (step : pending.forkchoiceUpdatedCustodyStep builder version params = (.ok answer, node))
    -- The answer reports a valid payload.
    (valid : answer.payloadStatus.status = .valid) :
    -- The exact ledger blocks run on the recorded states from the opening to the closing hash.
    node.Consecutive (first.latestBlockHash (by decide)) blocks
      (last.latestBlockHash (by decide)) := by
  have links := selected.parent_hashes
  clear selected
  generalize first.latestBlockHash (by decide) = opening at links ⊢
  -- Each suffix reaches the update and either has only accepted calls or starts on a valid parent.
  suffices Node.Reachable before pending ∧
      (AcceptedSubmissions before parents pending ∨ ∃ s, before.validPostState opening = some s) ∧
      node.Consecutive opening blocks (last.latestBlockHash (by decide)) from this.2.2
  induction calls generalizing opening blocks with
  | nil =>
    cases paid
    simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at links
    subst opening
    exact ⟨.refl, .inl .nil, .nil⟩
  | @cons n next final parent rest args reply json call status tail ih =>
    cases paid with
    | cons paid restPaid =>
    have called := Node.Reachable.newPayload (newPayloadVersion .glamsterdam) args
      (Node.Reachable.refl (start := n))
    rw [call] at called
    have allLinks := links
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at links
    obtain ⟨rfl, links⟩ := links
    obtain ⟨reached, suffix, chain⟩ := ih restPaid (prior.trans called) step _ links
    refine ⟨called.trans reached, ?_⟩
    rcases status with accepted | ⟨validNow, fresh⟩
    · -- The accepted block has no valid state for its child to run on.
      have waiting : AcceptedSubmissions next rest final := by
        rcases suffix with waiting | ⟨s, known⟩
        · exact waiting
        obtain ⟨b, wrote, acceptedBlock, -⟩ := parent.record_of_accepted json call accepted
        obtain ⟨_, held, good⟩ := Node.validPostState_eq_some_iff.mp known
        rw [wrote, Node.recordBlock, Std.TreeMap.getElem?_insert_self] at held
        cases held
        rw [good] at acceptedBlock
        cases acceptedBlock
      have deferred := AcceptedSubmissions.cons json call accepted waiting
      obtain ⟨_, closing⟩ := Node.validPostState_of_forkchoiceUpdatedCustodyStep decoded step valid
      rw [head] at closing
      exact ⟨.inl deferred, deferred.consecutive allLinks (.cons paid restPaid) made prior step
        closing⟩
    · -- The parent was valid at submission and the transition still holds after the update.
      have later := reached.forkchoiceUpdatedCustody builder version params
      rw [step] at later
      obtain ⟨bound, encoded⟩ := json
      obtain ⟨_, _, pre, _, known, -, -⟩ :=
        Node.stateTransition_of_fresh_valid (by decide) encoded fresh call validNow
      have answered : parent.AnsweredFreshValid start node :=
        ⟨bound, n, next, args, reply, prior, encoded, fresh, call, validNow, later⟩
      obtain ⟨extendsParent, named, _, _, held, ran, recorded⟩ :=
        VerifiedParent.transition_of_answered made root paid answered
      exact ⟨.inr ⟨pre, known⟩, .cons held extendsParent named ran recorded chain⟩

/-- Submit the selected envelopes in order, with any Engine calls after each submission. -/
inductive InterleavedSubmissions :
    Node → List (VerifiedParent preset config checks) → Node → Prop where
  /-- There are no more submissions. -/
  | nil {n} : InterleavedSubmissions n [] n
  /-- One accepted or fresh valid reply, any further calls, then the remaining submissions. -/
  | cons {n next later final parent rest}
      (call : MixedSubmissions n [parent] next)
      (gap : Node.Reachable next later)
      (tail : InterleavedSubmissions later rest final) :
      InterleavedSubmissions n (parent :: rest) final

/-- A selected block accepted earlier collides with the final block at its hash. -/
def VerifiedParent.ReplacementCollision (parent : VerifiedParent preset config checks)
    (block : Block .glamsterdam Execution.Transactions.Transaction) (start node : Node) : Prop :=
  let hash := parent.signed.message.payload.blockHash
  ∃ before after b c,
    -- The node accepted the selected request on the way to the final node.
    Node.Reachable start before ∧ AcceptedSubmissions before [parent] after ∧
    Node.Reachable after node ∧
    -- The entry just after the call holds the ledger block.
    after.blocks[hash]? = some b ∧ b.full = ⟨.glamsterdam, block⟩ ∧
    -- Its replacement under that hash gives a Keccak-256 collision.
    node.blocks[hash]? = some c ∧ Node.BlockCollision b c

/-- A valid update gives the ledger transitions across intervening calls or a block collision. -/
theorem VerifiedParents.consecutive_or_collision_of_interleaved
    -- The signed run selects these envelopes.
    (selected : VerifiedParents run post parents)
    -- The ledger pairs each envelope with its execution block.
    {blocks : List (Block .glamsterdam Execution.Transactions.Transaction)}
    (paid : List.Forall₂ VerifiedParent.Executed parents blocks)
    -- The execution anchor and its initial state.
    {chainConfig : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial : Execution.State.State} {total : Nat} {start : Node}
    -- The node starts at the anchor.
    (made : Node.ofAnchor chainConfig transition anchor initial total = some start)
    -- The steps reach the node of the first submission.
    (prior : Node.Reachable start before)
    -- Assumed: the final node knows no block under the parent hash of the anchor (no hash cycle).
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The selected requests can have other calls between them and before the update.
    (calls : InterleavedSubmissions before parents pending)
    -- The forkchoice state and optional payload attributes.
    {state : ForkchoiceState} {attributes : Option Lean.Json}
    -- The update decodes to that state.
    (decoded : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- Its head is the last selected hash, or the opening hash for an empty ledger.
    (head : state.headBlockHash = last.latestBlockHash (by decide))
    -- The response to the update.
    {answer : ForkchoiceUpdatedResponse}
    -- The node answers an update of any version; Gloas calls version 4.
    (step : pending.forkchoiceUpdatedCustodyStep builder version params = (.ok answer, node))
    -- The answer reports a valid payload.
    (valid : answer.payloadStatus.status = .valid) :
    -- The ledger blocks run on the states of the final node, in order.
    node.Consecutive (first.latestBlockHash (by decide)) blocks (last.latestBlockHash (by decide)) ∨
    -- Or an accepted ledger block collides with its replacement at the same hash.
    ∃ parent block, (parent, block) ∈ parents.zip blocks ∧
      parent.ReplacementCollision block start node := by
  have links := selected.parent_hashes
  obtain ⟨_, closing⟩ := Node.validPostState_of_forkchoiceUpdatedCustodyStep decoded step valid
  rw [head] at closing
  have update := Node.Reachable.forkchoiceUpdatedCustody builder version params
    (Node.Reachable.refl (start := pending))
  rw [step] at update
  clear selected step
  generalize first.latestBlockHash (by decide) = opening at links ⊢
  -- Work backwards from the closing state, keeping the state that each suffix starts on.
  suffices Node.Reachable before pending ∧
      ((∃ s, node.validPostState opening = some s) ∧
        node.Consecutive opening blocks (last.latestBlockHash (by decide)) ∨
       ∃ parent block, (parent, block) ∈ parents.zip blocks ∧
         parent.ReplacementCollision block start node) from
    this.2.imp And.right id
  induction calls generalizing blocks opening with
  | nil =>
    cases paid
    simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at links
    subst opening
    exact ⟨.refl, .inl ⟨⟨_, closing⟩, .nil⟩⟩
  | @cons n next later final parent rest call gap tail ih =>
    cases paid with
    | @cons _ block _ _ paid restPaid =>
    cases call with
    | @cons _ _ _ _ _ args reply json submit status done =>
    cases done
    have called := Node.Reachable.newPayload (newPayloadVersion .glamsterdam) args
      (Node.Reachable.refl (start := n))
    rw [submit] at called
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at links
    obtain ⟨rfl, links⟩ := links
    obtain ⟨reached, suffix⟩ := ih restPaid ((prior.trans called).trans gap) update _ links
    refine ⟨called.trans (gap.trans reached), ?_⟩
    rcases suffix with ⟨⟨s, recorded⟩, chain⟩ | ⟨p, q, mem, clash⟩
    · have remaining := gap.trans (reached.trans update)
      rcases status with accepted | ⟨validNow, fresh⟩
      · -- Only the entry just after the accepted call is known to hold the selected block.
        obtain ⟨b, wrote, waiting, same⟩ := parent.record_of_accepted json submit accepted
        have held : next.blocks[parent.signed.message.payload.blockHash]? = some b := by
          rw [wrote, Node.recordBlock, Std.TreeMap.getElem?_insert_self]
        rcases Node.Reachable.stateTransition_or_collision_of_accepted made (prior.trans called)
            remaining root held waiting recorded with ⟨pre, known, ran⟩ | ⟨c, found, clash⟩
        · obtain ⟨_, _, -, built⟩ := paid.1
          obtain ⟨extendsParent, named⟩ := header_of_payloadBlock built
          rw [same _ paid] at known ran
          simp only [extendsParent] at known ran
          exact .inl ⟨⟨pre, known⟩, .cons known extendsParent named ran recorded chain⟩
        · exact .inr ⟨parent, block, List.mem_cons_self, n, next, b, c, prior,
            .cons json submit accepted .nil, remaining, held, same _ paid, found, clash⟩
      · -- A fresh valid reply already supplied the transition.
        obtain ⟨bound, encoded⟩ := json
        have answered : parent.AnsweredFreshValid start node :=
          ⟨bound, n, next, args, reply, prior, encoded, fresh, submit, validNow, remaining⟩
        obtain ⟨extendsParent, named, pre, _, known, ran, stored⟩ :=
          VerifiedParent.transition_of_answered made root paid answered
        exact .inl ⟨⟨pre, known⟩, .cons known extendsParent named ran stored chain⟩
    · exact .inr ⟨p, q, List.mem_cons_of_mem _ mem, clash⟩

end EthLib.Engine
