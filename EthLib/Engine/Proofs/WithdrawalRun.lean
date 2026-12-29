module

public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.Transition.Payload
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
public import EthLib.Engine.Proofs.ExecutionEngine
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Withdrawal
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.ForkBoundary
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

/-! ## Signed envelopes on a branch

The [fork choice][epbs] verifies a full parent locally before admitting its child.

[epbs]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

/-- A history of successful Gloas handlers with fixed signature checks and no removals.

The execution chain may differ between envelope events. -/
inductive GloasHistory (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset .glamsterdam)
    (anchorBlock : BeaconBlock preset .glamsterdam) : Store preset .glamsterdam → Type where
  /-- The initial store has no verified payload. -/
  | anchor {store} (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
      GloasHistory config checks anchorState anchorBlock store
  /-- A tick need not move the clock forward. -/
  | tick {store after time} (prior : GloasHistory config checks anchorState anchorBlock store)
      (ok : store.onTick config time = .ok after) :
      GloasHistory config checks anchorState anchorBlock after
  /-- A block may already be known. -/
  | block {store after sources signed}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      (ok : store.onBlock config checks sources signed = .ok after) :
      GloasHistory config checks anchorState anchorBlock after
  /-- An attestation from a block or the wire. -/
  | attestation {store after vote carried}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      (ok : store.onAttestation config checks vote carried = .ok after) :
      GloasHistory config checks anchorState anchorBlock after
  /-- An attester slashing. -/
  | attesterSlashing {store after slashing}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      (ok : store.onAttesterSlashing config checks slashing = .ok after) :
      GloasHistory config checks anchorState anchorBlock after
  /-- A vote of the payload committee. -/
  | payloadAttestation {store after message carried}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      (ok : store.onPayloadAttestationMessage config checks (by decide) message carried =
        .ok after) :
      GloasHistory config checks anchorState anchorBlock after
  /-- The envelope handler may write again at a root it has already verified. -/
  | envelope {store after} {sources : BlockSources preset .glamsterdam}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      (chain : BlockChain) (signed : SignedExecutionPayloadEnvelope preset .glamsterdam)
      (concrete : sources.engine = executionEngine chain)
      (ok : store.onExecutionPayloadEnvelope config checks sources (by decide) signed = .ok after) :
      GloasHistory config checks anchorState anchorBlock after

namespace GloasHistory

variable {anchorState : BeaconState preset .glamsterdam}
  {anchorBlock : BeaconBlock preset .glamsterdam} {store : Store preset .glamsterdam}

/-- The first envelope accepted at a root, with the chain used at that event. -/
def firstEnvelope (root : Root) : {s : Store preset .glamsterdam} →
    GloasHistory config checks anchorState anchorBlock s →
    Option (BlockChain × SignedExecutionPayloadEnvelope preset .glamsterdam)
  | _, .anchor _ => none
  | _, .tick prior _ | _, .block prior _ | _, .attestation prior _ |
    _, .attesterSlashing prior _ | _, .payloadAttestation prior _ => prior.firstEnvelope root
  | _, .envelope (store := before) prior chain signed _ _ =>
    -- Only a write that changes membership can be the first one at this root.
    if before.isPayloadVerified (by decide) root then prior.firstEnvelope root
    else if root = signed.message.beaconBlockRoot then some (chain, signed) else none

/-- Forgetting the chains gives an ordinary reachable store. -/
theorem reachable (history : GloasHistory config checks anchorState anchorBlock store) :
    Store.Reachable config anchorState anchorBlock store := by
  induction history with
  | anchor made => exact .anchor made
  | tick _ ok ih => exact ih.tick ok
  | block _ ok ih => exact ih.block ok
  | attestation _ ok ih => exact ih.attestation ok
  | attesterSlashing _ ok ih => exact ih.attesterSlashing ok
  | payloadAttestation _ ok ih => exact ih.payloadAttestation ok
  | envelope _ _ _ _ ok ih => exact ih.envelope ok

/-- Each block transition in the store used the checks of this history. -/
private theorem imports (history : GloasHistory config checks anchorState anchorBlock store) :
    store.BlockStatesFromParents config (· = checks) anchorState anchorBlock := by
  have rules := Store.BlockStatesFromParents.rules (config := config)
    (anchorState := anchorState) (anchorBlock := anchorBlock) (· = checks)
  induction history with
  | anchor made => exact rules.anchor made
  | tick _ ok ih => exact rules.quiet ih (.of_onTick ok)
  | block prior ok ih => exact rules.block rfl prior.reachable ih ok
  | attestation _ ok ih => exact rules.quiet ih (.of_onAttestation ok)
  | attesterSlashing _ ok ih => exact rules.quiet ih (.of_onAttesterSlashing ok)
  | payloadAttestation _ ok ih => exact rules.quiet ih (.of_onPayloadAttestationMessage ok)
  | envelope _ _ _ _ ok ih => exact rules.quiet ih (.of_onExecutionPayloadEnvelope ok)

/-- A verified root keeps the state on which its first envelope passed both layers' checks. -/
private theorem verified (history : GloasHistory config checks anchorState anchorBlock store)
    -- The store has verified the payload at this root.
    {root : Root} (held : store.isPayloadVerified (by decide) root = true) :
    -- The first envelope names the root.
    ∃ parent : VerifiedParent preset config checks, parent.signed.message.beaconBlockRoot = root ∧
      -- It used the execution chain of that event.
      history.firstEnvelope root = some (parent.chain, parent.signed) ∧
      -- The store still holds the state used at that event.
      store.blockStates[root]? = some parent.post := by
  have g : Fork.glamsterdam ≤ .glamsterdam := by decide
  induction history with
  | anchor made =>
    obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields made
    simp [Store.isPayloadVerified, (fields g).2.1] at held
  | tick _ ok ih =>
    rw [Store.isPayloadVerified, Store.onTick_payloads ok g] at held
    rw [(Store.QuietStep.of_onTick ok).blockStates]
    exact ih held
  | block prior ok ih =>
    rw [Store.isPayloadVerified, Store.onBlock_payloads ok g] at held
    obtain ⟨parent, names, firstWrite, stored⟩ := ih held
    obtain ⟨_, known⟩ := prior.reachable.known_of_blockState stored
    exact ⟨parent, names, firstWrite, (Store.onBlock_blockStates_of_found ok known).trans stored⟩
  | attestation _ ok ih =>
    rw [Store.isPayloadVerified, Store.onAttestation_payloads ok g] at held
    rw [(Store.QuietStep.of_onAttestation ok).blockStates]
    exact ih held
  | attesterSlashing _ ok ih =>
    rw [Store.isPayloadVerified, Store.onAttesterSlashing_payloads ok g] at held
    rw [(Store.QuietStep.of_onAttesterSlashing ok).blockStates]
    exact ih held
  | payloadAttestation _ ok ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes ok
    exact ih held
  | @envelope before _ sources prior chain signed concrete ok ih =>
    rw [(Store.QuietStep.of_onExecutionPayloadEnvelope ok).blockStates]
    -- A later write leaves the first verification in the history.
    by_cases old : before.isPayloadVerified g root = true
    · simpa only [firstEnvelope, old, ↓reduceIte] using ih old
    have names := ((Store.onExecutionPayloadEnvelope_isPayloadVerified_iff ok root).mp
      held).resolve_left old
    obtain ⟨state, stored, -, checked, -⟩ := Store.onExecutionPayloadEnvelope_ok ok
    rw [concrete] at checked
    refine ⟨⟨state, chain, signed, checked⟩, names.symm, ?_, names.symm ▸ stored⟩
    rw [firstEnvelope, ite_eq_right old, ite_eq_left names]

/-- A block contributes the root of its parent exactly when it builds on the parent's payload. -/
def fullParentRoot : {x y : ForkedBeaconState preset} → Step config checks x y → List Root
  | _, _, .slot _ => []
  | _, _, .block engine signed due ok =>
    if (Step.block engine signed due ok).onFullParent then [signed.message.parentRoot] else []

/-- Each full parent uses the first envelope for its root, in the order of the signed run. -/
def Matches (history : GloasHistory config checks anchorState anchorBlock store)
    (run : Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := last })
    (parents : List (VerifiedParent preset config checks)) : Prop :=
  List.Forall₂ (fun parent root => parent.signed.message.beaconBlockRoot = root ∧
    history.firstEnvelope root = some (parent.chain, parent.signed)) parents
      (run.stepList fullParentRoot)

/-- The signed blocks of a run follow held parent links from the opening root to the tip. -/
inductive OnBranch (store : Store preset .glamsterdam) (start : Root)
    {first : BeaconState preset .glamsterdam} :
    {last : BeaconState preset .glamsterdam} →
    Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := last } → Root → Prop where
  /-- The opening block precedes the run. -/
  | nil : OnBranch (first := first) store start .nil start
  /-- A slot keeps the last block root. -/
  | slot {before after root}
      {pre : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := before }}
      {ok : advanceSlotAcross config checks { fork := .glamsterdam, state := before } =
        .ok { fork := .glamsterdam, state := after }} :
      OnBranch store start pre root → OnBranch store start (.snoc pre (.slot ok)) root
  /-- A signed block extends the branch at its parent root and ends at its own root. -/
  | block {before after engine signed due root}
      {pre : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := before }}
      {ok : applySignedBlock config checks engine before signed true = .ok after} :
      OnBranch store start pre signed.message.parentRoot →
      store.blocks[root]? = some signed.message →
      OnBranch store start (.snoc pre (.block engine signed due ok)) root

private def Selected (history : GloasHistory config checks anchorState anchorBlock store)
    (start tip : Root) (first post last : BeaconState preset .glamsterdam) : Prop :=
  ∃ (run : Run config checks { fork := .glamsterdam, state := first }
    { fork := .glamsterdam, state := last }), ∃ parents,
    OnBranch store start run tip ∧ VerifiedParents run post parents ∧ history.Matches run parents

variable {start tip : Root} {history : GloasHistory config checks anchorState anchorBlock store}

/-- Slot processing keeps the parent at its post-state even across an epoch boundary. -/
private theorem Selected.slots {after : BeaconState preset .glamsterdam} {slot : Slot}
    (selected : history.Selected start tip first post last)
    (ok : processSlots config checks last slot = .ok after) :
    history.Selected start tip first post after := by
  refine invariant_of_processSlots (history.Selected start tip first post) ?_ selected ok
  rintro s t ⟨run, parents, path, prior, matched⟩ advanced
  have across : advanceSlotAcross config checks ⟨.glamsterdam, s⟩ = .ok ⟨.glamsterdam, t⟩ := by
    rw [advanceSlotAcross_of_before (by simp [Config.nextConsensusFork]), advanced]
    rfl
  refine ⟨run.snoc (.slot across), parents, path.slot, prior.slot, ?_⟩
  simpa only [Matches, Run.stepList, fullParentRoot, List.append_nil] using matched

/-- A held child extends the run by the intervening slots and one checked signed block. -/
private theorem Selected.block
    -- A block on the selected branch and its parent.
    {root : Root} {parent : BeaconBlock preset .glamsterdam}
    {engine : ExecutionEngine preset .glamsterdam} {signed : SignedBeaconBlock preset .glamsterdam}
    {after : BeaconState preset .glamsterdam}
    -- The store holds the child at this root.
    (found : store.blocks[root]? = some signed.message)
    -- The child differs from the anchor.
    (other : signed.message ≠ anchorBlock)
    -- The child names this held parent.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The parent also differs from the anchor.
    (above : parent ≠ anchorBlock)
    -- The parent has this post-state.
    (held : store.blockStates[signed.message.parentRoot]? = some last)
    -- The signed transition starts at that post-state.
    (transition : Consensus.stateTransition config checks engine last signed true = .ok after)
    -- The run so far ends there.
    (selected : history.Selected start signed.message.parentRoot first last last) :
    -- The extended run ends at the child's post-state.
    history.Selected start root first after after := by
  have g : Fork.glamsterdam ≤ .glamsterdam := by decide
  obtain ⟨steps, rfl⟩ := stateTransition_steps transition
  obtain ⟨run, parents, path, prior, matched⟩ := selected.slots steps.advancedOk
  have due : upgradeDue config ⟨.glamsterdam, steps.advanced⟩ = false :=
    upgradeDue_of_before (by simp [Config.nextConsensusFork])
  let step := Step.block engine signed due steps.applied
  have roots : (run.snoc step).stepList fullParentRoot = run.stepList fullParentRoot ++
      (if step.onFullParent then [signed.message.parentRoot] else []) := rfl
  cases full : step.onFullParent with
  | false =>
    refine ⟨run.snoc step, parents, path.block found, prior.empty full, ?_⟩
    simpa only [Matches, roots, full, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      using matched
  | true =>
    -- The slots kept the bid of the held parent, so the two tests of fullness agree.
    have status : Store.parentPayloadStatus signed.message parent = .full := by
      apply (Store.parentPayloadStatus_eq_full_iff g).mpr
      simpa only [step, Step.onFullParent, g, ↓reduceDIte, decide_eq_true_eq,
        (processSlots_latestBid steps.advancedOk).2,
        history.reachable.blockState_latestBid known held above g] using full
    rcases history.reachable.anchor_or_parentVerified g root _ found with
      same | ⟨_, parentFound, checked⟩
    · exact absurd same other
    rw [known, Option.some.injEq] at parentFound
    subst parentFound
    obtain ⟨witness, names, source, stored⟩ := history.verified (checked status)
    rw [held, Option.some.injEq] at stored
    refine ⟨run.snoc step, parents ++ [witness], path.block found,
      .full witness (stored ▸ prior) full, ?_⟩
    -- The new entry names exactly this parent, even if another branch has verified payloads.
    rw [Matches, roots, full, ite_eq_left rfl]
    exact List.rel_append matched (.cons ⟨names, source⟩ .nil)

/-- A walk to a non-anchor block gives the signed run, verified parents and withdrawal ledger. -/
theorem withdrawal_accounting
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store comes from one history with fixed checks and a concrete engine per envelope.
    (history : GloasHistory config checks anchorState anchorBlock store)
    -- The selected node, ancestor and target slot.
    {node ancestor : ForkChoiceNode} {slot : Slot}
    -- The walk back from the node reaches this ancestor.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- Its block differs from the anchor.
    (other : store.blocks[ancestor.root]? ≠ some anchorBlock) :
    -- The endpoints are the held post-states of the ancestor and the selected node.
    ∃ first last, store.blockStates[ancestor.root]? = some first ∧
      store.blockStates[node.root]? = some last ∧
      -- The run checks the signed blocks between them.
      ∃ run : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := last },
        -- Each signed block extends this branch, including blocks on empty parents.
        OnBranch store ancestor.root run node.root ∧
        -- Full parents use the first accepted envelopes for their roots, in branch order.
        ∃ parents, VerifiedParents run last parents ∧ history.Matches run parents ∧
          -- Each of their execution blocks credits the recipients at the withdrawal step.
          ∃ blocks, List.Forall₂ VerifiedParent.Executed parents blocks ∧
            -- The opening list and charges are the executed lists and the pending suffix.
            (((first.payloadExpectedWithdrawals (by decide)).data.toList ++
                run.stepList Step.chargedWithdrawals).map executionWithdrawal =
              blocks.flatMap (fun block => block.withdrawals (by decide)) ++
                (last.payloadExpectedWithdrawals (by decide)).data.toList.map executionWithdrawal ∨
              -- Or the withdrawal roots of one selected parent hide a SHA-256 collision.
              ∃ parent ∈ parents, parent.WithdrawalCollision) := by
  obtain ⟨_, start, -⟩ := Store.getAncestor_le walk
  obtain ⟨_, tip, -⟩ := Store.getAncestor_ok_cases walk
  obtain ⟨first, opened, -⟩ := history.imports start
  obtain ⟨last, closed, -⟩ := history.imports tip
  -- Every parent on this segment has a post-state produced by a block transition.
  have branch : store.blocks[node.root]? ≠ some anchorBlock ∧
      history.Selected ancestor.root node.root first last last := by
    refine history.reachable.induction_of_getAncestor
      (fun r s => store.blocks[r]? ≠ some anchorBlock ∧ history.Selected ancestor.root r first s s)
      ?_ anchorSlot history.imports walk closed opened ⟨other, .nil, [], .nil, .nil, .nil⟩
    rintro root parent s t checks' engine signed found known held above rfl ok ⟨prior, selected⟩
    exact ⟨fun eq => above (Option.some.inj (found.symm.trans eq)),
      selected.block found above known (fun eq => prior (eq ▸ known)) held ok⟩
  obtain ⟨run, parents, path, selected, matched⟩ := branch.2
  exact ⟨first, last, opened, closed, run, path, parents, selected, matched,
    selected.withdrawal_accounting⟩

end GloasHistory

end EthLib.Engine
