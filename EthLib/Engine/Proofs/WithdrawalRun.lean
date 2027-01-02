module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.Transition.Payload
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
public import EthLib.Engine.Proofs.ExecutionEngine
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Withdrawal
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Execution.Proofs.Blocks.SystemCall

/-!
# Proofs: withdrawals executed along a Gloas run

We relate the pending list of [EIP-7732] to the withdrawal step of [EIP-4895].

Each execution chain must run Amsterdam at its payload, so a Heze execution layer is not covered.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#state-transition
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
  /-- The chain runs Amsterdam at the payload, not a later fork of the execution layer. -/
  amsterdam : chain.config.activeFork signed.message.payload.blockNumber.toNat
    signed.message.payload.timestamp.toNat = some .glamsterdam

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

/-- The concrete engine check supplies the block and the actual withdrawal step. -/
theorem VerifiedParent.executed (parent : VerifiedParent preset config checks) :
    ∃ block, parent.Executed block := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, bound, accepted⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp parent.verified
  obtain ⟨lists, encoded, block, built, -, post, passed⟩ :=
    (executionEngine_accepts_iff_of_gloas (by decide) parent.amsterdam).mp accepted
  obtain ⟨-, -, hashes, output, _, recent, applied, -, -, result⟩ := stateTransition_eq_ok passed
  obtain ⟨body, rfl⟩ := applyBody_steps applied
  refine ⟨block, ⟨bound, lists, encoded, built⟩,
    withdrawals_of_payloadBlock (by decide) (by decide) built,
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

The [fork choice][epbs] counts a block as full only once it has verified its payload locally.

[epbs]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#fork-choice-changes
-/

/-- A history of successful Gloas handlers with no payload removals.

Blocks and envelopes use fixed signature checks; the other handlers may use any setting.

Each envelope uses a concrete execution engine, whose chain may differ between envelopes.

That chain runs Amsterdam at the payload of the envelope. -/
inductive GloasHistory (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset .glamsterdam)
    (anchorBlock : BeaconBlock preset .glamsterdam) : Store preset .glamsterdam → Prop where
  /-- The store built from the anchor, with no verified payload. -/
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
  | attestation {store after vote carried} {other : SignatureChecks}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      (ok : store.onAttestation config other vote carried = .ok after) :
      GloasHistory config checks anchorState anchorBlock after
  /-- An attester slashing. -/
  | attesterSlashing {store after slashing} {other : SignatureChecks}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      (ok : store.onAttesterSlashing config other slashing = .ok after) :
      GloasHistory config checks anchorState anchorBlock after
  /-- A vote of the payload committee. -/
  | payloadAttestation {store after message carried} {other : SignatureChecks}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      (ok : store.onPayloadAttestationMessage config other (by decide) message carried =
        .ok after) :
      GloasHistory config checks anchorState anchorBlock after
  /-- The envelope handler may write again at a root it has already verified. -/
  | envelope {store after signed} {sources : BlockSources preset .glamsterdam}
      (prior : GloasHistory config checks anchorState anchorBlock store)
      -- The engine is that of a chain, which runs Amsterdam at the payload.
      (concrete : ∃ chain, sources.engine = executionEngine chain ∧
        chain.config.activeFork signed.message.payload.blockNumber.toNat
          signed.message.payload.timestamp.toNat = some .glamsterdam)
      (ok : store.onExecutionPayloadEnvelope config checks sources (by decide) signed = .ok after) :
      GloasHistory config checks anchorState anchorBlock after

/-- Each block of a run is held in the store and names the root before it, from the opening root. -/
inductive RunOnBranch (store : Store preset .glamsterdam) (start : Root)
    {first : BeaconState preset .glamsterdam} :
    {last : BeaconState preset .glamsterdam} →
    Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := last } → Root → Prop where
  /-- The opening block precedes the run. -/
  | nil : RunOnBranch (first := first) store start .nil start
  /-- A slot keeps the last block root. -/
  | slot {before after root}
      {pre : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := before }}
      {ok : advanceSlotAcross config checks { fork := .glamsterdam, state := before } =
        .ok { fork := .glamsterdam, state := after }} :
      RunOnBranch store start pre root → RunOnBranch store start (.snoc pre (.slot ok)) root
  /-- A signed block extends the branch at its parent root and ends at its own root. -/
  | block {before after engine signed due root}
      {pre : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := before }}
      {ok : applySignedBlock config checks engine before signed true = .ok after} :
      RunOnBranch store start pre signed.message.parentRoot →
      store.blocks[root]? = some signed.message →
      RunOnBranch store start (.snoc pre (.block engine signed due ok)) root

/-- The store holds the envelope message and the post-state of each full parent of the run.

The parents come in the order of the run. -/
def FullParentsStored (store : Store preset .glamsterdam)
    (run : Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := last })
    (parents : List (VerifiedParent preset config checks)) : Prop :=
  List.Forall₂
    (fun parent root => (store.payloads (by decide))[root]? = some parent.signed.message ∧
      store.blockStates[root]? = some parent.post)
    parents (run.stepList Step.fullParentRoots)

namespace GloasHistory

variable {anchorState : BeaconState preset .glamsterdam}
  {anchorBlock : BeaconBlock preset .glamsterdam} {store : Store preset .glamsterdam}

/-- Forgetting the fixed checks and the concrete engines gives a reachable store. -/
private theorem reachable (history : GloasHistory config checks anchorState anchorBlock store) :
    Store.Reachable config anchorState anchorBlock store := by
  induction history with
  | anchor made => exact .anchor made
  | tick _ ok ih => exact ih.tick ok
  | block _ ok ih => exact ih.block ok
  | attestation _ ok ih => exact ih.attestation ok
  | attesterSlashing _ ok ih => exact ih.attesterSlashing ok
  | payloadAttestation _ ok ih => exact ih.payloadAttestation ok
  | envelope _ _ ok ih => exact ih.envelope ok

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
  | envelope _ _ ok ih => exact rules.quiet ih (.of_onExecutionPayloadEnvelope ok)

/-- The envelope held at a root passed both layers' checks on the state still held there. -/
private theorem verified (history : GloasHistory config checks anchorState anchorBlock store)
    -- The store holds this envelope message at this root.
    {root : Root} {message : ExecutionPayloadEnvelope preset .glamsterdam}
    (held : (store.payloads (by decide))[root]? = some message) :
    -- A signed envelope with this message passed both checks on the state held at the root.
    ∃ parent : VerifiedParent preset config checks, parent.signed.message = message ∧
      store.blockStates[root]? = some parent.post := by
  have g : Fork.glamsterdam ≤ .glamsterdam := by decide
  induction history with
  | anchor made =>
    obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields made
    simp [(fields g).2.1] at held
  | tick _ ok ih =>
    rw [Store.onTick_payloads ok g] at held
    rw [(Store.QuietStep.of_onTick ok).blockStates]
    exact ih held
  | block prior ok ih =>
    rw [Store.onBlock_payloads ok g] at held
    obtain ⟨parent, named, stored⟩ := ih held
    obtain ⟨_, known⟩ := prior.reachable.known_of_blockState stored
    exact ⟨parent, named, (Store.onBlock_blockStates_of_found ok known).trans stored⟩
  | attestation _ ok ih =>
    rw [Store.onAttestation_payloads ok g] at held
    rw [(Store.QuietStep.of_onAttestation ok).blockStates]
    exact ih held
  | attesterSlashing _ ok ih =>
    rw [Store.onAttesterSlashing_payloads ok g] at held
    rw [(Store.QuietStep.of_onAttesterSlashing ok).blockStates]
    exact ih held
  | payloadAttestation _ ok ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes ok
    exact ih held
  | @envelope before _ signed sources prior concrete ok ih =>
    rw [Store.onExecutionPayloadEnvelope_payloads ok] at held
    rw [(Store.QuietStep.of_onExecutionPayloadEnvelope ok).blockStates]
    split_ifs at held with same
    · -- The latest write at this root was checked against the state held there.
      subst root
      cases held
      obtain ⟨state, stored, -, checked, -⟩ := Store.onExecutionPayloadEnvelope_ok ok
      obtain ⟨chain, engine, amsterdam⟩ := concrete
      rw [engine] at checked
      exact ⟨{ post := state, chain, signed, verified := checked, amsterdam }, rfl, stored⟩
    · exact ih held

private def Selected (store : Store preset .glamsterdam) (start tip : Root)
    (first post last : BeaconState preset .glamsterdam) : Prop :=
  ∃ (run : Run config checks { fork := .glamsterdam, state := first }
    { fork := .glamsterdam, state := last }), ∃ parents,
    RunOnBranch store start run tip ∧ VerifiedParents run post parents ∧
      FullParentsStored store run parents

variable {start tip : Root} {history : GloasHistory config checks anchorState anchorBlock store}

/-- Slot processing within Gloas extends the run and keeps the post-state of the last block. -/
private theorem Selected.slots {after : BeaconState preset .glamsterdam} {slot : Slot}
    -- The run so far ends at the state where the slots start.
    (selected : Selected (config := config) (checks := checks) store start tip first post last)
    -- The slots process up to the target.
    (ok : processSlots config checks last slot = .ok after)
    -- The target is before the first slot of the Heze fork epoch.
    (beforeHeze : slot.toNat < config.HEZE_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    Selected (config := config) (checks := checks) store start tip first post after := by
  -- Each intermediate slot is below the target, so the bound passes to the earlier slots.
  have extend : after.slot.toNat < config.HEZE_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat →
      Selected (config := config) (checks := checks) store start tip first post after := by
    refine invariant_of_processSlots (fun s =>
      s.slot.toNat < config.HEZE_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat →
        Selected (config := config) (checks := checks) store start tip first post s)
      ?_ (fun _ => selected) ok
    intro s t ih advanced early
    have next : t.slot.toNat = s.slot.toNat + 1 := advanceSlot_slot advanced
    obtain ⟨run, parents, path, prior, stored⟩ := ih (by omega)
    have across : advanceSlotAcross config checks ⟨.glamsterdam, s⟩ = .ok ⟨.glamsterdam, t⟩ := by
      rw [advanceSlotAcross_of_before, advanced]
      · rfl
      · intro upgrade scheduled
        simp only [Config.nextConsensusFork, Option.mem_def, Option.some.injEq] at scheduled
        subst scheduled
        rwa [← next]
    have roots : (run.snoc (.slot across)).stepList Step.fullParentRoots =
        run.stepList Step.fullParentRoots := List.append_nil _
    refine ⟨run.snoc (.slot across), parents, path.slot, prior.slot, ?_⟩
    rwa [FullParentsStored, roots]
  exact extend (by rwa [(processSlots_slot ok).2])

/-- A held child extends the run by the intervening slots and one checked signed block. -/
private theorem Selected.block (history : GloasHistory config checks anchorState anchorBlock store)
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
    -- The child is before the first slot of the Heze fork epoch.
    (beforeHeze : signed.message.slot.toNat <
      config.HEZE_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The run so far ends there.
    (selected : Selected (config := config) (checks := checks) store start
      signed.message.parentRoot first last last) :
    -- The extended run ends at the child's post-state.
    Selected (config := config) (checks := checks) store start root first after after := by
  have g : Fork.glamsterdam ≤ .glamsterdam := by decide
  obtain ⟨steps, rfl⟩ := stateTransition_steps transition
  obtain ⟨run, parents, path, prior, stored⟩ := selected.slots steps.advancedOk beforeHeze
  have due : upgradeDue config ⟨.glamsterdam, steps.advanced⟩ = false := by
    refine upgradeDue_of_before fun upgrade scheduled => ?_
    simp only [Config.nextConsensusFork, Option.mem_def, Option.some.injEq] at scheduled
    subst scheduled
    rwa [steps.advanced_slot]
  let step := Step.block engine signed due steps.applied
  have roots : (run.snoc step).stepList Step.fullParentRoots = run.stepList Step.fullParentRoots ++
      (if step.onFullParent then [signed.message.parentRoot] else []) := rfl
  cases full : step.onFullParent with
  | false =>
    refine ⟨run.snoc step, parents, path.block found, prior.empty full, ?_⟩
    simpa only [FullParentsStored, roots, full, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      using stored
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
    -- The fork choice admitted the child only after it verified the payload of the parent.
    obtain ⟨message, payload⟩ := Option.isSome_iff_exists.mp
      ((Std.TreeMap.contains_eq_isSome_getElem? (t := store.payloads g)).symm.trans
        (checked status))
    obtain ⟨witness, named, verifiedOn⟩ := history.verified payload
    have post : last = witness.post := by rwa [held, Option.some.injEq] at verifiedOn
    refine ⟨run.snoc step, parents ++ [witness], path.block found,
      .full witness (post ▸ prior) full, ?_⟩
    rw [FullParentsStored, roots, full, ite_eq_left rfl]
    exact List.rel_append stored (.cons ⟨named ▸ payload, verifiedOn⟩ .nil)

/-- A walk to a non-anchor block gives the signed run, verified parents and withdrawal ledger.

The node must be before the Heze fork epoch, since the run stays in Gloas. -/
theorem withdrawal_accounting
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store comes from one history with fixed checks and a concrete engine per envelope.
    (history : GloasHistory config checks anchorState anchorBlock store)
    -- A held node, the ancestor and the target slot.
    {node ancestor : ForkChoiceNode} {slot : Slot}
    -- The walk back from the node reaches this ancestor.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- Its block differs from the anchor.
    (other : store.blocks[ancestor.root]? ≠ some anchorBlock)
    -- The post-state of the node is before the first slot of the Heze fork epoch.
    (beforeHeze : ∀ state, store.blockStates[node.root]? = some state →
      state.slot.toNat < config.HEZE_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The endpoints are the held post-states of the ancestor and the node.
    ∃ first last, store.blockStates[ancestor.root]? = some first ∧
      store.blockStates[node.root]? = some last ∧
      -- The run checks the signed blocks between them.
      ∃ run : Run config checks { fork := .glamsterdam, state := first }
        { fork := .glamsterdam, state := last },
        -- Each signed block extends this branch, including blocks on empty parents.
        RunOnBranch store ancestor.root run node.root ∧
        -- Full parents have verified envelopes and states held in the store, in branch order.
        ∃ parents, VerifiedParents run last parents ∧ FullParentsStored store run parents ∧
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
      (last.slot.toNat < config.HEZE_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat →
        Selected (config := config) (checks := checks) store ancestor.root node.root
          first last last) := by
    refine history.reachable.getAncestor_induction
      (fun r s => store.blocks[r]? ≠ some anchorBlock ∧
        (s.slot.toNat < config.HEZE_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat →
          Selected (config := config) (checks := checks) store ancestor.root r first s s))
      ?_ anchorSlot history.imports walk closed opened
      ⟨other, fun _ => ⟨.nil, [], .nil, .nil, .nil⟩⟩
    rintro root parent s t checks' engine signed found known held above rfl ok ⟨prior, selected⟩
    refine ⟨fun eq => above (Option.some.inj (found.symm.trans eq)), fun early => ?_⟩
    -- A parent state is at an earlier slot than its child, so the bound passes down the walk.
    have slots := stateTransition_slot ok
    rw [slots.2] at early
    exact Selected.block history found above known (fun eq => prior (eq ▸ known)) held ok early
      (selected (Nat.lt_trans (UInt64.lt_iff_toNat_lt.mp slots.1) early))
  obtain ⟨run, parents, path, selected, stored⟩ := branch.2 (beforeHeze last closed)
  exact ⟨first, last, opened, closed, run, path, parents, selected, stored,
    selected.withdrawal_accounting⟩

end GloasHistory

end EthLib.Engine
