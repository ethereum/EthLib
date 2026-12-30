module

public import EthLib.Engine.Proofs.Node.Accepted
public import EthLib.Engine.Proofs.WithdrawalHistory
import all EthLib.Engine.Proofs.WithdrawalHistory
import EthLib.Engine.Proofs.ConsensusRoute

/-!
# Proofs: deferred execution of the selected Gloas payloads

The node [accepts][submit] the selected envelopes in order.

One valid [update][update] to the last payload gives the transitions of the withdrawal ledger.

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

/-- Later submissions at distinct hashes keep every earlier block, still accepted. -/
private theorem AcceptedSubmissions.stored
    -- The node accepted each envelope in turn.
    (calls : AcceptedSubmissions before parents pending)
    -- No two submissions have the same hash.
    (distinct : (parents.map fun p => p.signed.message.payload.blockHash).Nodup) :
    -- The calls reach the node before the update.
    Node.Reachable before pending ∧
      -- Every other entry stays the same.
      (∀ x ∉ parents.map (fun p => p.signed.message.payload.blockHash),
        pending.blocks[x]? = before.blocks[x]?) ∧
      -- Each submitted hash still holds the accepted block of its envelope.
      ∀ p ∈ parents, ∃ b, pending.blocks[p.signed.message.payload.blockHash]? = some b ∧
        b.validity.isAccepted = true ∧
        ∀ block, p.Executed block → b.full = ⟨.glamsterdam, block⟩ := by
  induction calls with
  | nil => exact ⟨.refl, fun _ _ => rfl, by simp⟩
  | @cons n next final parent rest params answer json step accepted tail ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨reached, unchanged, stored⟩ := ih nodup
    obtain ⟨b, wrote, waiting, same⟩ := parent.record_of_accepted json step accepted
    have called := Node.Reachable.newPayload (newPayloadVersion .glamsterdam) params
      (Node.Reachable.refl (start := n))
    rw [step] at called
    refine ⟨called.trans reached, ?_, ?_⟩
    · intro x outside
      simp only [List.map_cons, List.mem_cons, not_or] at outside
      rw [unchanged x outside.2, wrote, Node.recordBlock_lookup_of_ne _ _ outside.1]
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | later
      · refine ⟨b, ?_, waiting, same⟩
        rw [unchanged _ fresh, wrote]
        simp only [Node.recordBlock, Std.TreeMap.getElem?_insert_self]
      · exact stored p later

variable {builder : Node.Builder} {version : Nat} {params : Lean.Json}

/-- The update keeps the exact submitted full blocks, even if validation fails. -/
theorem AcceptedSubmissions.full_of_update
    -- The node accepted the envelopes in order.
    (calls : AcceptedSubmissions before parents pending)
    -- Assumption: each submitted hash occurs once, so no call replaces an earlier block.
    (distinct : (parents.map fun p => p.signed.message.payload.blockHash).Nodup)
    -- Any reply, including a method error.
    {reply : Except EngineError ForkchoiceUpdatedResponse}
    -- An update of any version follows the last submission; Gloas calls version 4.
    (step : pending.forkchoiceUpdatedCustodyStep builder version params = (reply, node))
    -- One of the submitted envelopes.
    {parent : VerifiedParent preset config checks} (mem : parent ∈ parents)
    -- Its execution block in the ledger.
    {block : Block .glamsterdam Execution.Transactions.Transaction} (paid : parent.Executed block) :
    -- That full block remains under the submitted hash.
    (node.blocks[parent.signed.message.payload.blockHash]?).map KnownBlock.full =
      some ⟨.glamsterdam, block⟩ := by
  obtain ⟨_, held, -, same⟩ := (calls.stored distinct).2.2 parent mem
  rw [Node.full_of_forkchoiceUpdatedCustodyStep step, held, Option.map_some, same _ paid]

variable {first last post : BeaconState preset .glamsterdam}
  {run : Run config checks { fork := .glamsterdam, state := first }
    { fork := .glamsterdam, state := last }}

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
    -- Assumption: each submitted hash occurs once, so no call replaces an earlier block.
    (distinct : (parents.map fun p => p.signed.message.payload.blockHash).Nodup)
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
  obtain ⟨reached, -, stored⟩ := calls.stored distinct
  obtain ⟨s, closing⟩ := Node.validPostState_of_forkchoiceUpdatedCustodyStep decoded step valid
  rw [head] at closing
  clear calls distinct selected
  generalize first.latestBlockHash (by decide) = opening at links ⊢
  -- Work backwards from the one state that the answer supplies.
  suffices (∃ pre, node.validPostState opening = some pre) ∧
      node.Consecutive opening blocks (last.latestBlockHash (by decide)) from this.2
  induction paid generalizing opening with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at links
    subst opening
    exact ⟨⟨s, closing⟩, .nil⟩
  | @cons parent block parents blocks paid _ ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at links
    obtain ⟨rfl, links⟩ := links
    obtain ⟨⟨after, recorded⟩, tail⟩ :=
      ih (fun p mem => stored p (List.mem_cons_of_mem _ mem)) _ links
    obtain ⟨b, held, accepted, same⟩ := stored parent (by simp)
    obtain ⟨_, _, -, built⟩ := paid.1
    obtain ⟨extendsParent, named⟩ := header_of_payloadBlock built
    -- The state needed by the tail is exactly the result of this accepted block.
    obtain ⟨pre, known, ran⟩ :=
      Node.stateTransition_of_forkchoiceUpdatedCustodyStep made (prior.trans reached) held
        accepted step recorded
    rw [same block paid] at known ran
    simp only [extendsParent] at known ran
    exact ⟨⟨pre, known⟩, .cons known extendsParent named ran recorded tail⟩

end EthLib.Engine
