module

public import EthLib.Consensus.Proofs.Transition.Payload
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
public import EthLib.Engine.Proofs.ExecutionEngine
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Withdrawal
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Execution.Proofs.Blocks.SystemCall

/-!
# Proofs: withdrawals executed along a Gloas run

We relate the pending list of [EIP-7732] to the withdrawal step of [EIP-4895].

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
[EIP-4895]: https://eips.ethereum.org/EIPS/eip-4895#state-transition
-/

@[expose] public section

namespace EthLib.Engine

open Base Consensus Execution.Blocks Serialization.Ssz
open Execution.State (TransactionState)

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A signed parent envelope verified on its block's post-state with the execution chain. -/
structure VerifiedParent (preset : Preset) (config : Config) (checks : SignatureChecks) where
  /-- The state immediately after the parent block. -/
  post : BeaconState preset .glamsterdam
  /-- The chain on which the execution layer checks this payload. -/
  chain : BlockChain
  /-- The envelope of the parent. -/
  signed : SignedExecutionPayloadEnvelope preset .glamsterdam
  /-- The envelope passes both consensus and execution checks. -/
  verified : verifyExecutionPayloadEnvelope config checks (executionEngine chain) post
    (by decide) signed = .ok ()

/-- The roots of the payload's withdrawals and of the expected ones hide a SHA-256 collision. -/
def VerifiedParent.WithdrawalCollision (parent : VerifiedParent preset config checks) : Prop :=
  let payload := parent.signed.message.payload.withdrawals (by decide)
  let expected := parent.post.payloadExpectedWithdrawals (by decide)
  let shape := SszType.desc (Withdrawals preset .glamsterdam)
  ∃ left right,
    valueTree shape (SszType.toValue payload) = .ok left ∧
    valueTree shape (SszType.toValue expected) = .ok right ∧
    ∃ x y, findMessageCollision left.messages right.messages = some (x, y) ∧
      x ∈ left.messages ∧ y ∈ right.messages ∧ MessageCollision x y

/-- The envelope's engine request builds this block, which passes the chain's transition. -/
def VerifiedParent.Executed (parent : VerifiedParent preset config checks)
    (block : Block .glamsterdam Execution.Transactions.Transaction) : Prop :=
  let envelope := parent.signed.message
  let bid := parent.post.latestExecutionPayloadBid (by decide)
  -- Use the request that the envelope check sends to the engine.
  (∃ bound lists,
    let request := envelope.newPayloadRequest bid.blobKzgCommitments.data bound
    request.requestsList = .ok lists ∧
    payloadBlock parent.chain.config envelope.payload request.parentBeaconBlockRoot lists =
      some ⟨.glamsterdam, block⟩) ∧
  -- The conversion keeps every field of every withdrawal in order.
  block.withdrawals (by decide) =
    (envelope.payload.withdrawals (by decide)).data.toList.map executionWithdrawal ∧
  -- The body runs on the state and recent hashes of this chain, without overrides.
  ∃ hashes, recentHashes parent.chain.recent = .ok hashes ∧
    ∃ body : ApplyBodyRun parent.chain.config
      (blockEnvironment parent.chain.config hashes block.header) block
      { preState := parent.chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ } {},
      stateTransition parent.chain block false = .ok body.result.block.applyChanges ∧
      -- Read the two sides of the withdrawal step, before any later system calls.
      ∀ address,
        ((TransactionState.ofBlock body.withdrawn.blockState).getAccount address).balance.toNat =
          ((TransactionState.ofBlock body.txs.body.blockState).getAccount address).balance.toNat +
            withdrawnTo (block.withdrawals (by decide)) address

/-- Reading the payload at Amsterdam and building its block preserves the withdrawal list. -/
private theorem withdrawals_of_payloadBlock
    -- A Gloas payload and the inputs to the block conversion.
    {cfg : ChainConfig} {p : Consensus.ExecutionPayload preset .glamsterdam}
    {root : Since .dencun .glamsterdam Root} {lists : Since .pectra .glamsterdam (List ByteArray)}
    {block : Block .glamsterdam Execution.Transactions.Transaction}
    -- The conversion succeeds at Amsterdam.
    (built : payloadBlock cfg p root lists = some ⟨.glamsterdam, block⟩) :
    -- The block holds the payload's withdrawals in order.
    block.withdrawals (by decide) =
      (p.withdrawals (by decide)).data.toList.map executionWithdrawal := by
  obtain ⟨any, converted, -, -, payload, _, _, _, _, read, -, -, -, -, made⟩ :=
    payloadBlock_eq_some_iff.mp built
  have kept := (sinceValue_of_atFork read).1
  unfold anyPayloadOf at converted
  split at converted
  · cases converted
    -- Both structures have withdrawals at this fork.
    have same : payload.withdrawals (by decide) =
        (p.withdrawals (by decide)).data.toList.map executionWithdrawal :=
      Option.some.inj kept
    simp only [ExecutionPayload.toBlock, ExecutionPayload.toBlockUnchecked, bind_ok_iff,
      Base.pure_eq_ok, Except.ok.injEq] at made
    obtain ⟨_, ⟨_, -, _, -, _, -, _, -, rfl⟩, -, -, rfl⟩ := made
    exact same
  · cases converted

/-- The concrete engine check supplies the block and the actual withdrawal step. -/
theorem VerifiedParent.executed (parent : VerifiedParent preset config checks) :
    ∃ block, parent.Executed block := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, bound, accepted⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp parent.verified
  obtain ⟨lists, encoded, block, built, -, post, passed⟩ :=
    (executionEngine_accepts_iff_of_gloas (by decide)).mp accepted
  obtain ⟨-, -, hashes, output, _, recent, applied, -, -, result⟩ := stateTransition_eq_ok passed
  obtain ⟨body, rfl⟩ := applyBody_steps applied
  refine ⟨block, ⟨bound, lists, encoded, built⟩, withdrawals_of_payloadBlock built,
    hashes, recent, body, result ▸ passed, ?_⟩
  -- The body joins the same transaction state that the withdrawal operation returns.
  obtain ⟨tx, ran, joined⟩ := body.withdrawnOk (by decide)
  have step : Execution.Blocks.processWithdrawals .glamsterdam body.txs.body.blockState
      (block.withdrawals (by decide)) = .ok body.withdrawn.blockState := by
    obtain ⟨_, -, same⟩ := BodyState.joinCall_eq_ok joined
    rw [same]
    exact bind_ok_iff.mpr ⟨tx, ran, rfl⟩
  exact fun address => (getAccount_processWithdrawals step address).1

/-- The execution block carries the pending list unless the two SSZ computations collide. -/
private theorem VerifiedParent.withdrawals_eq_or_collision
    {parent : VerifiedParent preset config checks}
    {block : Block .glamsterdam Execution.Transactions.Transaction}
    (paid : parent.Executed block) :
    block.withdrawals (by decide) =
      (parent.post.payloadExpectedWithdrawals (by decide)).data.toList.map executionWithdrawal ∨
    parent.WithdrawalCollision := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨_, payload, expected⟩, -⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp parent.verified
  -- Successful roots supply the two size bounds.
  rcases SszType.hashTreeRoot_binding (SszType.sized_of_hashTreeRoot payload)
      (SszType.sized_of_hashTreeRoot expected) payload expected with same | collision
  · left
    rw [paid.2.1, same]
  · exact .inr collision

/-- For each block of a Gloas run on a full parent, an envelope verified at the parent's post-state.

The opening state must be the state right after a block, before any slot processing.

Slots keep the last post-state and every block replaces it. -/
inductive VerifiedParents {first : BeaconState preset .glamsterdam} :
    {last : BeaconState preset .glamsterdam} →
    Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := last } →
    BeaconState preset .glamsterdam → List (VerifiedParent preset config checks) → Prop where
  /-- The empty run selects no payload. -/
  | nil : VerifiedParents (first := first) .nil first []
  /-- A slot advances the state used for the next block, leaving the parent in place. -/
  | slot {before after post parents}
      {pre : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := before }}
      {ok : advanceSlotAcross config checks { fork := .glamsterdam, state := before } =
        .ok { fork := .glamsterdam, state := after }} :
      VerifiedParents pre post parents → VerifiedParents (.snoc pre (.slot ok)) post parents
  /-- A block on an empty parent selects no payload. -/
  | empty {before after post parents engine signed due}
      {pre : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := before }}
      {ok : applySignedBlock config checks engine before signed true = .ok after} :
      VerifiedParents pre post parents →
      (Step.block engine signed due ok).onFullParent = false →
      VerifiedParents (.snoc pre (.block engine signed due ok)) after parents
  /-- A block on a full parent takes an envelope verified at the last block's post-state. -/
  | full {before after parents engine signed due}
      {pre : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := before }}
      {ok : applySignedBlock config checks engine before signed true = .ok after}
      (parent : VerifiedParent preset config checks) :
      VerifiedParents pre parent.post parents →
      (Step.block engine signed due ok).onFullParent = true →
      VerifiedParents (.snoc pre (.block engine signed due ok)) after (parents ++ [parent])

variable {first last post : BeaconState preset .glamsterdam}
  {run : Run config checks { fork := .glamsterdam, state := first }
    { fork := .glamsterdam, state := last }}
  {parents : List (VerifiedParent preset config checks)}

/-- Slot steps preserve the withdrawals of the latest block. -/
private theorem VerifiedParents.pending (selected : VerifiedParents run post parents) :
    (last.payloadExpectedWithdrawals (by decide)).data =
      (post.payloadExpectedWithdrawals (by decide)).data := by
  induction selected with
  | nil | full | empty => rfl
  | @slot _ _ _ _ _ ok _ ih =>
    exact (payloadExpectedWithdrawals_advanceSlotAcross (Nat.le_refl _) (Nat.le_refl _) ok).trans ih

/-- Opening and charged withdrawals are the executed then the ending ones, or SHA-256 collides. -/
theorem VerifiedParents.withdrawal_accounting
    -- Assumed: each full parent has an envelope verified at its own post-state.
    (selected : VerifiedParents run post parents) :
    -- Each selected parent executes one block, with credits at the withdrawal step.
    ∃ blocks, List.Forall₂ VerifiedParent.Executed parents blocks ∧
      -- Preserve order and indices, including those of the opening list.
      (((first.payloadExpectedWithdrawals (by decide)).data.toList ++
          run.stepList Step.chargedWithdrawals).map executionWithdrawal =
        blocks.flatMap (fun block => block.withdrawals (by decide)) ++
          (last.payloadExpectedWithdrawals (by decide)).data.toList.map executionWithdrawal ∨
        -- The only alternative is a collision for one of the selected parents.
        ∃ parent ∈ parents, parent.WithdrawalCollision) := by
  have gloas : Fork.glamsterdam ≤ .glamsterdam := by decide
  have capella : Fork.shapella ≤ .glamsterdam := by decide
  induction selected with
  | nil => exact ⟨[], .nil, .inl (by simp [Run.stepList])⟩
  | @slot _ _ _ _ _ ok _ ih =>
    -- A slot changes neither side of the ledger.
    have kept := payloadExpectedWithdrawals_advanceSlotAcross (Nat.le_refl _) (Nat.le_refl _) ok
    dsimp only at kept
    simpa only [Run.stepList, Step.chargedWithdrawals, List.append_nil, kept] using ih
  | @empty _ _ _ _ _ _ _ _ ok _ empty ih =>
    -- An empty parent neither pays the old list nor charges a new one.
    simp only [Step.onFullParent, gloas, ↓reduceDIte, decide_eq_false_iff_not] at empty
    have kept := payloadExpectedWithdrawals_applySignedBlock_of_parentEmpty (by decide) empty ok
    simpa only [Run.stepList, Step.chargedWithdrawals, capella, gloas, ↓reduceDIte,
      empty, ↓reduceIte, List.append_nil, kept] using ih
  | full parent prior full ih =>
    -- The selected payload consumes the old list even when the new list is empty.
    obtain ⟨blocks, paid, ledger⟩ := ih
    obtain ⟨block, executed⟩ := parent.executed
    refine ⟨blocks ++ [block], List.rel_append paid (.cons executed .nil), ?_⟩
    rcases ledger with ledger | ⟨earlier, mem, collision⟩
    · rcases VerifiedParent.withdrawals_eq_or_collision executed with same | collision
      · left
        simp only [Step.onFullParent, gloas, ↓reduceDIte, decide_eq_true_eq] at full
        simp only [Run.stepList, Step.chargedWithdrawals, capella, gloas, ↓reduceDIte,
          full, ↓reduceIte, ← List.append_assoc, List.map_append, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, same]
        rw [List.map_append] at ledger
        rw [ledger, prior.pending]
      · exact .inr ⟨parent, by simp, collision⟩
    · exact .inr ⟨earlier, List.mem_append_left _ mem, collision⟩

end EthLib.Engine
