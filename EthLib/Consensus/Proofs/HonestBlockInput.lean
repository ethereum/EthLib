module

public import EthLib.Consensus.HonestBuilder
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Transition.StateTransition
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.HonestBuilder
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.MixesKept
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ParentRequests
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: the block of an honest proposer passes the steps before its operations

The steps of a block that an honest proposer may build pass, up to its operations.

From Gloas they include the parent payload and the bid of the block.

From Altair, without parent requests, the steps keep what the attestations read.

From PQ, the bid of an external builder signed with leanXMSS passes and keeps those reads too.

From Heze the steps also pass when the parent payload and withdrawals succeed with requests.

The state they reach then agrees with the state after that payload on what the attestations read.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType Cryptography.Vrf

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The choices of an honest proposer that builds its own payload, with any parent requests.

On a full parent the block may carry any requests that the parent bid commits to.

It does not fix the vote on the deposit contract, the deposits or the requests of Electra to Fulu.

Those matter only before Heze, and the honest block below fixes them. -/
structure HonestBlockWithRequests (config : Config) (state : BeaconState preset fork)
    (key : Signatures.SecretKey) (vrfSeed : Bytes32) (block : BeaconBlock preset fork) :
    Prop where
  /-- The block is at the slot of the state. -/
  slot : block.slot = state.slot
  /-- It names the proposer of that slot. -/
  proposer : getBeaconProposerIndex state = .ok block.proposerIndex
  /-- Its parent is the latest block header of the state. -/
  parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot
  /-- Before PQ its RANDAO reveal is the signature of the epoch of its slot by the key. -/
  reveal : ∀ before : fork < .pq,
    getEpochSignature config state block key = .ok (block.body.randaoReveal before)
  /-- From PQ its VRF reveal is the reveal of the slot of the state, from the seed. -/
  vrfReveal : ∀ pq : .pq ≤ fork, block.body.vrfReveal pq = computeVrfProof vrfSeed state.slot
  /-- It carries no proposer slashing. -/
  proposerSlashings : block.body.proposerSlashings.data = #[]
  /-- It carries no attester slashing. -/
  attesterSlashings : block.body.attesterSlashings.data = #[]
  /-- It carries no voluntary exit. -/
  voluntaryExits : block.body.exits = #[]
  /-- From Capella to Heze it carries no change of withdrawal credentials. -/
  changes : ∀ capella : .shapella ≤ fork ∧ fork < .pq,
    (block.body.blsToExecutionChanges capella).data = #[]
  /-- From Altair to Heze its sync aggregate sets no bit. -/
  syncBits : ∀ altair : .altair ≤ fork ∧ fork < .pq,
    ∀ bit ∈ (block.body.syncAggregate altair).syncCommitteeBits.bits.toList, bit = false
  /-- From Altair to Heze its sync aggregate carries the signature of the point at infinity. -/
  syncSignature : ∀ altair : .altair ≤ fork ∧ fork < .pq,
    (block.body.syncAggregate altair).syncCommitteeSignature = Signatures.G2_POINT_AT_INFINITY
  /-- From Gloas the proposer builds its own payload: its bid names the reserved builder index.

  It has no value, and its signature is the empty one: the point at infinity before PQ. -/
  selfBuilt : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.builderIndex = BUILDER_INDEX_SELF_BUILD ∧
      (block.body.signedExecutionPayloadBid gloas).message.value = 0 ∧
      (block.body.signedExecutionPayloadBid gloas).signatureEmpty = true
  /-- From Gloas its bid is for the slot of the state. -/
  bidSlot : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.slot = state.slot
  /-- From Gloas its bid builds on the latest block hash, or on the hash of the parent bid.

  The second case builds on the payload of the parent, when that payload was revealed. -/
  bidParentHash : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        state.latestBlockHash gloas ∨
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash
  /-- From Gloas the payload of its bid is a new block of the execution layer. -/
  bidBlockHash : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.blockHash ≠
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash
  /-- From Gloas its bid names the block root at the slot before that of the state. -/
  bidParentRoot : ∀ gloas : .glamsterdam ≤ fork, getBlockRootAtSlot state (state.slot - 1) =
    .ok (block.body.signedExecutionPayloadBid gloas).message.parentBlockRoot
  /-- From Gloas its bid names the mix of the current epoch. -/
  bidRandao : ∀ gloas : .glamsterdam ≤ fork, getRandaoMix state (getCurrentEpoch state) =
    .ok (block.body.signedExecutionPayloadBid gloas).message.prevRandao
  /-- From Gloas its bid commits to at most the blobs of a block at the current epoch. -/
  bidBlobs : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat
  /-- From Gloas it carries the requests that the parent bid commits to, when it builds on them.

  Those are the requests of the parent payload.

  Before Heze their root is their hash tree root.

  From Heze a parent of an earlier fork commits to the form of its own fork. -/
  parentRequestsRoot : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash →
      parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
          (block.body.parentExecutionRequests gloas) =
        .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot
  /-- From Gloas it carries no request of the parent payload when it skips that payload.

  The parent payload step demands it. -/
  parentRequests : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash →
    (block.body.parentExecutionRequests gloas).isEmpty gloas = true
  /-- From Gloas to Heze it carries no payload attestation. -/
  payloadAttestations : ∀ gloas : .glamsterdam ≤ fork ∧ fork < .pq,
    (block.body.payloadAttestations gloas).data = #[]

/-- A block that an honest proposer may build at the slot of a state, with its secrets.

The secrets are its BLS secret key, and from PQ the seed of its VRF tree.

Each of its fields is a choice that an honest proposer may make, with two restrictions of the model.

It carries as many deposits as are due, and leaves out each operation it need not carry.

Its graffiti and its attestations are free.

Before Gloas its payload and its blob commitments are free too.

The content of its deposits is not fixed here either.

From Gloas its bid builds on the parent payload or on the payload before it.

Which one is the call of the fork choice, which is not modelled here.

The restrictions are these:

- From Gloas the proposer builds its own payload, so a bid of another builder is not covered.
- From Gloas to Heze the block carries no request of the parent payload.
  On a full parent, that parent payload must then have had no request.
  From PQ a full parent payload may carry requests. -/
structure HonestBlock (config : Config) (state : BeaconState preset fork)
    (key : Signatures.SecretKey) (vrfSeed : Bytes32) (block : BeaconBlock preset fork) :
    Prop extends HonestBlockWithRequests config state key vrfSeed block where
  /-- Before Heze it repeats the vote on the deposit contract that the state already holds. -/
  eth1 : ∀ before : fork < .hegota, block.body.eth1Data before = state.eth1Data before
  /-- Before Heze it carries as many deposits as the state expects. -/
  deposits : ∀ before : fork < .hegota,
    expectedDepositCount state before = .ok (block.body.deposits before).data.size
  /-- From Electra to Fulu it carries no request of the execution layer. -/
  requests : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
    (block.body.executionRequests electra).deposits.data = #[] ∧
      (block.body.executionRequests electra).withdrawals.data = #[] ∧
      (block.body.executionRequests electra).consolidations.data = #[]
  /-- From Gloas to Heze it carries no request of the parent payload, a restriction of the model.

  With the root of the requests, a full parent must then have a payload with no request. -/
  noParentRequestsBeforePq : ∀ gloas : .glamsterdam ≤ fork, fork < .pq →
    (block.body.parentExecutionRequests gloas).isEmpty gloas = true

/-- From Fulu, an honest block carries no deposit of the deposit contract. -/
theorem HonestBlock.deposits_eq_empty_of_fusaka {config : Config}
    {state : BeaconState preset fork} {key : Signatures.SecretKey} {vrfSeed : Bytes32}
    {block : BeaconBlock preset fork} (honest : HonestBlock config state key vrfSeed block)
    (fulu : .fusaka ≤ fork) (before : fork < .hegota) :
    (block.body.deposits before).data = #[] := by
  -- From Fulu the state expects no deposit, and the block carries as many as it expects.
  have expected := honest.deposits before
  rw [expectedDepositCount_of_fusaka fulu, Except.ok.injEq] at expected
  exact Array.eq_empty_of_size_eq_zero expected.symm

/-- Two states agree on what the attestations of a block read from Altair, and on its deposits.

Every budget that bounds the first state bounds the second. -/
structure AttestationReadsKept (config : Config)
  (state input : BeaconState preset fork) : Prop where
  /-- The slot is the same. -/
  slot : input.slot = state.slot
  /-- The registry is the same. -/
  validators : input.validators = state.validators
  /-- The previous justified checkpoint is the same. -/
  previousJustified : input.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint
  /-- The current justified checkpoint is the same. -/
  currentJustified : input.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint
  /-- The buffer of block roots is the same. -/
  blockRoots : input.blockRoots = state.blockRoots
  /-- The flags of the previous epoch are the same. -/
  previousParticipation : input.previousEpochParticipation = state.previousEpochParticipation
  /-- The flags of the current epoch are the same. -/
  currentParticipation : input.currentEpochParticipation = state.currentEpochParticipation
  /-- The fork versions are the same. -/
  forkVersions : input.forkVersions = state.forkVersions
  /-- The genesis validators root is the same. -/
  genesisValidatorsRoot : input.genesisValidatorsRoot = state.genesisValidatorsRoot
  /-- The committees of the previous and of the current epoch are the same. -/
  committees : ∀ epoch, getPreviousEpoch state ≤ epoch → epoch ≤ getCurrentEpoch state →
    CommitteesKept config epoch state input
  /-- Before Heze, the number of deposits that a block must carry is the same. -/
  deposits : ∀ before : fork < .hegota,
    expectedDepositCount input before = expectedDepositCount state before
  /-- The current sync committee is the same. -/
  syncCommittee : input.currentSyncCommittee = state.currentSyncCommittee
  /-- Every budget of the first state is a budget of the second. -/
  budget : ∀ budget scoreBound, WithinBudget budget scoreBound state →
    WithinBudget budget scoreBound input
  /-- From Gloas, no pending payment of the builders gains weight. -/
  payments : ∀ (gloas : .glamsterdam ≤ fork) (position : Nat)
    (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
    (input.builderPendingPayments gloas)[position].weight.toNat ≤
      (state.builderPendingPayments gloas)[position].weight.toNat

/-! ## The fields that the steps before the operations keep -/

/-- The fields of a state that the header and the execution part of a block keep. -/
private def keptOf (state : BeaconState preset fork) :=
  (state.slot, state.validators, state.previousJustifiedCheckpoint,
    state.currentJustifiedCheckpoint, state.blockRoots, state.previousEpochParticipation,
    state.currentEpochParticipation, state.forkVersions, state.genesisValidatorsRoot,
    state.currentSyncCommittee, state.randaoMixes, state.proposerLookahead, state.eth1Data,
    state.eth1DataVotes, state.eth1DepositIndex, state.depositRequestsStartIndex,
    state.pendingDeposits, state.slashings, state.inactivityScores,
    state.depositBalanceToConsume, state.exitBalanceToConsume)

/-- The execution part of a block keeps those fields. -/
private theorem keptOf_processBlockExecution {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    keptOf after = keptOf state := by
  -- The fields written after the withdrawals are none of the kept fields.
  refine processBlockExecution_of_writes (fun s t => keptOf t = keptOf s) rfl
    (fun one two => two.trans one) (fun ok => ?_) (fun _ _ => rfl) computed
  -- The withdrawals write only balances, builders and the bookkeeping of withdrawals.
  · refine processWithdrawals_of (fun s t => keptOf t = keptOf s) rfl (fun _ applied => ?_) ok
    refine applyExpectedWithdrawals_of_setters (fun s t => keptOf t = keptOf s) (fun _ => rfl)
      (fun one two => two.trans one) (fun withdrawn => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied
    rw [applyWithdrawal_eq withdrawn]
    rfl

/-! ## Each step passes -/

/-- The payment of the parent's builder passes, when an epoch has a slot. -/
private theorem settleParentPayment_exists {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (nonzero : preset.SLOTS_PER_EPOCH ≠ 0) :
    ∃ after, settleParentPayment state gloas = .ok after := by
  unfold settleParentPayment
  split
  · rename_i position located
    have lt := toNat_mod_lt (i := state.latestBlockHeader.slot) nonzero
    -- The position is below twice the slots of an epoch.
    have inRange : position.toNat < 2 * preset.SLOTS_PER_EPOCH.toNat := by
      unfold parentPaymentPosition slotPaymentPosition at located
      dsimp only at located
      split at located
      · cases located
        rw [UInt64.toNat_add]
        omega
      · split at located
        · cases located
          omega
        · cases located
    simp only [settleBuilderPayment, inRange, ↓reduceDIte, liftAccessor, Except.mapError]
    exact ⟨_, rfl⟩
  · dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- From Gloas the PQ lists of requests that hold no request change nothing.

They are the PQ registrations at Heze, and the voluntary exits from PQ. -/
private theorem pqRequests_of_isEmpty (gloas : .glamsterdam ≤ fork)
    {requests : ExecutionRequests preset fork} (empty : requests.isEmpty gloas = true) :
    ∀ state : BeaconState preset fork,
      processParentPqRegistrations state requests = .ok state ∧
      processParentVoluntaryExits config state requests = .ok state := by
  simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, beq_iff_eq] at empty
  obtain ⟨⟨-, counts⟩, onlyCounts⟩ := empty
  -- From Heze the two lists of PQ registrations are empty.
  have registrations : ∀ heze : .hegota ≤ fork,
      (requests.validatorPqRegistrations heze).data = #[] ∧
        (requests.builderPqRegistrations heze).data = #[] := by
    intro heze
    simp only [ExecutionRequests.pqCount, heze, ↓reduceDIte] at counts
    exact ⟨Array.size_eq_zero_iff.mp (by omega), Array.size_eq_zero_iff.mp (by omega)⟩
  -- From PQ the list of voluntary exits is empty.
  have pqOnly : ∀ pq : .pq ≤ fork, (requests.voluntaryExits pq).data = #[] := by
    intro pq
    simp only [ExecutionRequests.voluntaryExitRequestCount, pq, ↓reduceDIte] at onlyCounts
    exact Array.size_eq_zero_iff.mp (by omega)
  intro state
  refine ⟨?_, ?_⟩
  · unfold processParentPqRegistrations
    split
    · next heze =>
      simp [(registrations heze.1).1, (registrations heze.1).2, bind, Except.bind, pure,
        Except.pure]
    · rfl
  · unfold processParentVoluntaryExits
    split
    · next pq => simp [pqOnly pq, pure, Except.pure]
    · rfl

/-- From Gloas the parent payload of an honest block passes, and keeps what later steps read. -/
private theorem processParentExecutionPayload_honest {checks : SignatureChecks}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {state : BeaconState preset fork} {key : Signatures.SecretKey}
    {vrfSeed : Bytes32}
    -- The block is one that an honest proposer may build at the slot of the state.
    {block : BeaconBlock preset fork} (honest : HonestBlock config state key vrfSeed block)
    (noRequest : (block.body.parentExecutionRequests gloas).isEmpty gloas = true) :
    -- The parent payload passes, with a state `parented`.
    ∃ parented, processParentExecutionPayload config checks state gloas block.body =
      .ok parented ∧
      -- The fields that the header and the execution part keep stay.
      keptOf parented = keptOf state ∧
      -- With the old latest block hash, `parented` agrees on what a payload and a bid read.
      PayloadInputs state { parented with latestBlockHash := state.latestBlockHash } ∧
      -- No pending payment gains weight.
      (∀ (index : Nat) (inRange : index < 2 * preset.SLOTS_PER_EPOCH.toNat),
        (parented.builderPendingPayments gloas)[index].weight.toNat ≤
          (state.builderPendingPayments gloas)[index].weight.toNat) ∧
      -- Its latest block hash is the parent hash of the bid of the block.
      parented.latestBlockHash gloas =
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  by_cases empty : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash
  -- An empty parent keeps the state, and the bid builds on the latest block hash.
  · exact ⟨state, processParentExecutionPayload_of_empty empty noRequest,
      rfl, PayloadInputs.refl _, fun _ _ => Nat.le_refl _,
      ((honest.bidParentHash gloas).resolve_right empty).symm⟩
  have full := Classical.not_not.mp empty
  -- An epoch has a slot, since from Fulu the proposer is read at a position within an epoch.
  have spe : preset.SLOTS_PER_EPOCH ≠ 0 := by
    intro zero
    have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) gloas
    have read := honest.proposer
    unfold getBeaconProposerIndex at read
    simp [fulu, zero, throw, throwThe] at read
  -- The block roots are not empty, since the bid reads one.
  have sphr : preset.SLOTS_PER_HISTORICAL_ROOT ≠ 0 := by
    intro zero
    have read := (getBlockRootAtSlot_ok_iff.mp (honest.bidParentRoot gloas)).2.2.2
    unfold readCircular at read
    simp [zero] at read
  obtain ⟨settled, settledOk⟩ := settleParentPayment_exists (state := state) (gloas := gloas) spe
  have requests := noRequest
  have pqSteps := pqRequests_of_isEmpty (config := config) gloas requests
  simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, Array.isEmpty_iff] at requests
  obtain ⟨⟨⟨⟨⟨⟨deposits, withdrawals⟩, consolidations⟩, builderDeposits⟩, exits⟩, -⟩, -⟩ :=
    requests
  obtain ⟨registered, exited⟩ := pqSteps settled
  have settledEq := settleParentPayment_eq settledOk
  have settledInputs := payloadInputs_settleParentPayment settledOk
  refine ⟨{ settled with
      executionPayloadAvailability := fun _ =>
        ⟨(settled.executionPayloadAvailability gloas).bits.set
          (state.latestBlockHeader.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat true
          (toNat_mod_lt sphr)⟩
      latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash },
    ?_, ?_, ?_, fun index inRange => (settleParentPayment_weight_le settledOk index inRange :),
    full.symm⟩
  -- A full parent checks the root of its requests, which are empty, then settles its payment.
  · unfold processParentExecutionPayload applyParentExecutionPayload processParentRequests
    simp only [full, ne_eq, not_true_eq_false, ↓reduceIte, honest.parentRequestsRoot gloas full,
      ensure, deposits, withdrawals, consolidations, builderDeposits, exits, registered,
      exited, Array.foldlM_empty, Array.size_empty, settledOk, liftAccessor,
      writeCircular, sphr, ↓reduceDIte, Except.mapError, bind, Except.bind, pure, Except.pure]
  · show keptOf settled = keptOf state
    rw [settledEq]
    rfl
  · exact ⟨settledInputs.slot, settledInputs.genesisTime, settledInputs.randaoMixes,
      settledInputs.blockRoots, settledInputs.latestExecutionPayloadHeader,
      settledInputs.latestBlockHeader, rfl, settledInputs.latestExecutionPayloadBid,
      settledInputs.proposerLookahead⟩

/-- From Gloas the parent payload of an honest block with no parent request passes. -/
theorem processParentExecutionPayload_exists_of_honest {checks : SignatureChecks}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {state : BeaconState preset fork} {key : Signatures.SecretKey}
    {vrfSeed : Bytes32}
    -- The block is one that an honest proposer may build at the slot of the state.
    {block : BeaconBlock preset fork} (honest : HonestBlock config state key vrfSeed block)
    -- The block carries no request of the parent payload.
    (noRequest : (block.body.parentExecutionRequests gloas).isEmpty gloas = true) :
    -- The parent payload passes.
    ∃ parented, processParentExecutionPayload config checks state gloas block.body =
      .ok parented :=
  let ⟨parented, passed, _⟩ :=
    processParentExecutionPayload_honest (checks := checks) gloas honest noRequest
  ⟨parented, passed⟩


/-- The header of a block passes, when it is at the slot and names the proposer and the parent. -/
private theorem processBlockHeader_honest
    -- The encoding of a block body is lawful.
    [LawfulSszType (BeaconBlockBody preset fork)]
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block is at the slot of the state.
    (slot : block.slot = state.slot)
    -- The block names the proposer of the state.
    (proposer : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- The block names the root of the latest block header as its parent.
    (parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- The proposer is the validator `validator` of the registry.
    {validator : Validator} (found : getValidator state block.proposerIndex = .ok validator)
    -- The proposer is not slashed.
    (notSlashed : validator.slashed = false)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The body is sized.
    (sized : SszType.Sized block.body) :
    -- The header passes.
    ∃ headed, processBlockHeader state block = .ok headed := by
  obtain ⟨bodyRoot, rooted⟩ := hashTreeRoot_total sized
  simp only [processBlockHeader, ensure, slot, fresh, proposer, parent,
    rooted, found, notSlashed, liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure,
    Except.pure, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- From Gloas the bid of an honest block passes, on a state that keeps what the bid reads. -/
private theorem processExecutionPayloadBid_honest {checks : SignatureChecks}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {state current : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32}
    -- The block is one that an honest proposer may build at the slot of `state`.
    {block : BeaconBlock preset fork}
    (honest : HonestBlockWithRequests config state key vrfSeed block)
    -- The state `state` holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The state `current` keeps the slot of `state`.
    (slot : current.slot = state.slot)
    -- The state `current` keeps the block roots of `state`.
    (roots : current.blockRoots = state.blockRoots)
    -- The state `current` keeps the mixes of `state`.
    (mixes : current.randaoMixes = state.randaoMixes)
    -- The latest block hash of `current` is the parent hash of the bid.
    (hash : current.latestBlockHash gloas =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) :
    -- The bid passes on `current`.
    ∃ bidded, processExecutionPayloadBid config checks current gloas
      (block.body.signedExecutionPayloadBid gloas) = .ok bidded := by
  obtain ⟨builder, value, signature⟩ := honest.selfBuilt gloas
  have epoch : getCurrentEpoch current = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slot]
  -- Each check of the bid holds by a field of the block, on the fields that the state keeps.
  have checked : checkExecutionPayloadBid config checks current gloas
      (block.body.signedExecutionPayloadBid gloas) = .ok () := by
    refine checkExecutionPayloadBid_ok_iff.mpr
      ⟨?_, ?_, ?_, ?_, hash.symm, honest.bidBlockHash gloas, ?_, ?_⟩
    · simp [checkBidBuilder, builder, value, signature, ensure]
    · rw [epoch]
      exact honest.bidBlobs gloas
    · rw [slot]
      exact honest.bidSlot gloas
    · rw [slot]
      exact UInt64.lt_of_le_of_lt UInt64.zero_le fresh
    · unfold getBlockRootAtSlot
      rw [slot, roots]
      exact honest.bidParentRoot gloas
    · unfold getRandaoMix
      rw [epoch, mixes]
      exact honest.bidRandao gloas
  -- A self-built bid has no value, so it records no payment.
  simp only [processExecutionPayloadBid, checked, recordBidPayment_of_value_eq_zero value, bind,
    Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- At every fork the RANDAO reveal of an honest proposer passes, when the mixes are not empty.

Before PQ it needs these facts:

- The checks verify BLS signatures.
- The proposer has the public key of the secret key.
- The block is for a slot of the current epoch.
- The reveal is the signature of the epoch of that slot.

From PQ it needs these facts:

- The VRF root of the proposer commits to the seed.
- The reveal is the reveal of the slot of the state, from that seed.
- That slot is below `2^32`, the number of leaves of the tree. -/
theorem processRandao_ok_of_honestReveal {checks : SignatureChecks}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {proposerIndex : ValidatorIndex}
    {proposer : Validator}
    (nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0)
    (proposes : getBeaconProposerIndex state = .ok proposerIndex)
    (registered : getValidator state proposerIndex = .ok proposer)
    (blsChecked : ∀ _ : fork < .pq, checks.verify = Signatures.verify)
    (owned : ∀ _ : fork < .pq, proposer.pubkey = Signatures.skToPk key)
    (current : ∀ _ : fork < .pq, computeEpochAtSlot preset block.slot = getCurrentEpoch state)
    (signedBy : ∀ before : fork < .pq,
      getEpochSignature config state block key = .ok (block.body.randaoReveal before))
    (committed : ∀ _ : .pq ≤ fork, proposer.vrfRoot = computeVrfRoot vrfSeed)
    (revealed : ∀ pq : .pq ≤ fork,
      block.body.vrfReveal pq = computeVrfProof vrfSeed state.slot)
    (inTree : ∀ _ : .pq ≤ fork, state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    ∃ after, processRandao config checks state block.body = .ok after := by
  -- The reveal is valid at the fork of the state.
  have valid : randaoRevealValid config checks state block.body proposer = .ok true := by
    by_cases before : fork < .pq
    · have signed := signedBy before
      unfold getEpochSignature at signed
      simp only [current before] at signed
      -- Split the signature with its lemma, so the kernel never evaluates it.
      obtain ⟨domain, root, domained, rooted, verifies⟩ := signAtEpoch_verifies signed
      have domainDefault : getDomain config state DOMAIN_RANDAO = .ok domain := domained
      unfold randaoRevealValid
      simp only [before, liftAccessor, liftSsz, domainDefault, rooted, Except.mapError, bind,
        Except.bind, pure, Except.pure, ↓reduceDIte, blsChecked before, owned before, verifies]
    · have pq : .pq ≤ fork := Nat.le_of_not_lt before
      exact randaoRevealValid_computeVrfProof pq (committed pq) (revealed pq) (inTree pq)
  -- The mix of the epoch is read and written in a ring that is not empty.
  unfold processRandao getRandaoMix readCircular writeCircularRooted
  simp only [liftAccessor, proposes, registered, valid, Except.mapError, bind, Except.bind, pure,
    Except.pure, ensure, ↓reduceIte, nonzero, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- The vote on the deposit contract passes when the votes leave room for one more. -/
private theorem processEth1Data_room (before : fork < .hegota) {state : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (room : (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (fits : preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    ∃ after, processEth1Data before state body = .ok after := by
  -- The length of the period is a product that does not overflow.
  have product : Uint64.mulChecked preset.EPOCHS_PER_ETH1_VOTING_PERIOD preset.SLOTS_PER_EPOCH =
      .ok (preset.EPOCHS_PER_ETH1_VOTING_PERIOD * preset.SLOTS_PER_EPOCH) :=
    Uint64.mulChecked_ok_iff.mpr ⟨fits, by rw [UInt64.toNat_mul]; omega⟩
  have bound : ((state.eth1DataVotes before).data.push (body.eth1Data before)).size ≤
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [Array.size_push]
    omega
  unfold processEth1Data
  simp only [bound, ↓reduceDIte, liftAccessor, liftArith, product, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ## The budget -/

/-- A step that keeps the registry and the number of balances, and raises no balance.

It does not raise the stake sum. -/
private theorem stakeSum_le {state after : BeaconState preset fork}
    (validators : after.validators = state.validators)
    (sizes : after.balances.data.size = state.balances.data.size)
    (down : ∀ index, BalanceDown index state after) : stakeSum after ≤ stakeSum state := by
  unfold stakeSum
  rw [validators]
  -- Each term after the step is at most the term before, at the same position.
  refine List.Forall₂.sum_le_sum
    (List.forall₂_iff_get.mpr ⟨by simp [sizes], fun i lt lt' => ?_⟩)
  simp only [List.length_zipWith, Array.length_toList, Nat.lt_min] at lt lt'
  simp only [List.get_eq_getElem, List.getElem_zipWith, Array.getElem_toList]
  refine max_le_max (Nat.le_refl _) (UInt64.le_iff_toNat_le.mp ?_)
  -- The balance at the position after the step is at most the one before.
  obtain ⟨later, found, le⟩ := down i _ (Array.getElem?_eq_getElem lt'.2)
  rw [Array.getElem?_eq_getElem lt.2, Option.some.injEq] at found
  rw [found]
  exact le

/-- A step that keeps the registry and raises no balance keeps every budget. -/
private theorem withinBudget_kept {state input : BeaconState preset fork} {budget scoreBound : Nat}
    -- The step keeps the registry.
    (validators : input.validators = state.validators)
    -- The step keeps one balance for each validator.
    (matching : BalancesMatch state → BalancesMatch input)
    -- The step keeps a balance at each position, and raises none.
    (down : ∀ index, BalanceDown index state input)
    -- The step keeps the pending deposits.
    (pendingI : input.pendingDeposits = state.pendingDeposits)
    -- The step keeps the slashings.
    (slashingsI : input.slashings = state.slashings)
    -- The step keeps the inactivity scores.
    (scoresI : input.inactivityScores = state.inactivityScores)
    -- The step keeps the deposit balance left to consume.
    (depositI : input.depositBalanceToConsume = state.depositBalanceToConsume)
    -- The step keeps the exit balance left to consume.
    (exitI : input.exitBalanceToConsume = state.exitBalanceToConsume)
    -- The budget bounds the state before the step.
    (holds : WithinBudget budget scoreBound state) :
    -- The budget bounds the state after the step.
    WithinBudget budget scoreBound input := by
  have matched := matching holds.matched
  have sizes : input.balances.data.size = state.balances.data.size := by
    have before := holds.matched
    unfold BalancesMatch at matched before
    rw [matched, before, validators]
  have pending : pendingDepositSum input = pendingDepositSum state := by
    unfold pendingDepositSum
    rw [pendingI]
  refine ⟨?_, matched, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BeaconState.RegistryWithinLimit
    rw [validators]
    exact holds.within
  · rw [validators]
    exact holds.capped
  -- The stake sum does not rise, and the pending deposits stay.
  · have := stakeSum_le validators sizes down
    have := holds.funded
    omega
  · unfold slashedBalanceSum
    rw [slashingsI]
    exact holds.slashed
  · rw [scoresI]
    exact holds.scored
  · rw [depositI, exitI]
    exact holds.carried

/-- The steps of an honest block before its operations pass, and keep the deposit reads. -/
theorem stateBeforeOperations_honestBlock_deposits [LawfulSszType (BeaconBlockBody preset fork)]
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {checks : SignatureChecks} (blsChecked : fork < .pq → checks.verify = Signatures.verify)
    {state : BeaconState preset fork} {key : Signatures.SecretKey} {vrfSeed : Bytes32}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    -- An honest proposer may build the block, which from Gloas carries no parent payload request.
    (honest : HonestBlock config state key vrfSeed block)
    -- The proposer holds the public key of the secret key, and is not slashed.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      (fork < .pq → validator.pubkey = Signatures.skToPk key) ∧ validator.slashed = false)
    (committed : ∀ _ : .pq ≤ fork, ∀ validator,
      getValidator state block.proposerIndex = .ok validator →
        validator.vrfRoot = computeVrfRoot vrfSeed)
    (inTree : ∀ _ : .pq ≤ fork, state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Before Heze, the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The number of slots of a voting period fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- From Gloas, the body is sized.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas, the execution part of the block passes after its header, an assumption.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed)
    -- From Gloas, the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config checks state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    (noParentRequests : ∀ gloas : .glamsterdam ≤ fork, .pq ≤ fork →
      (block.body.parentExecutionRequests gloas).isEmpty gloas = true) :
    -- The steps before the operations pass, with a state `input`.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      -- The state `input` names the proposer of the block.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- From Altair, `input` agrees with the state on what the attestations read.
      AttestationReadsKept config state input ∧
      -- The state `input` keeps the next deposit index.
      input.eth1DepositIndex = state.eth1DepositIndex ∧
      -- Before Heze, `input` keeps the deposit contract data.
      (∀ before : fork < .hegota, input.eth1Data before = state.eth1Data before) ∧
      -- The state `input` keeps the pending deposits.
      input.pendingDeposits = state.pendingDeposits ∧
      -- The state `input` keeps the inactivity scores.
      input.inactivityScores = state.inactivityScores ∧
      MixesKeptBut (getCurrentEpoch state) state input := by
  obtain ⟨validator, found, pubkey, notSlashed⟩ := owned
  have nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero
    rw [zero] at apart
    simp at apart
  -- From Gloas the parent payload passes first, and keeps the fields that the later steps read.
  have parentedExists : ∃ parented, (if gloas : .glamsterdam ≤ fork then
        processParentExecutionPayload config checks state gloas block.body
      else pure state) = .ok parented ∧ keptOf parented = keptOf state ∧
      PayloadInputs state { parented with latestBlockHash := state.latestBlockHash } ∧
      (∀ (gloas : .glamsterdam ≤ fork) (index : Nat)
        (inRange : index < 2 * preset.SLOTS_PER_EPOCH.toNat),
        (parented.builderPendingPayments gloas)[index].weight.toNat ≤
          (state.builderPendingPayments gloas)[index].weight.toNat) ∧
      ∀ gloas : .glamsterdam ≤ fork, parented.latestBlockHash gloas =
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨parented, ok, kept, inputs, weights, hash⟩ :=
        processParentExecutionPayload_honest gloas honest (if before : fork < .pq then
          honest.noParentRequestsBeforePq gloas before
        else noParentRequests gloas (Nat.le_of_not_lt before))
      exact ⟨parented, by simp only [gloas, ↓reduceDIte]; exact ok, kept, inputs,
        fun _ => weights, fun _ => hash⟩
    · exact ⟨state, by simp only [gloas, ↓reduceDIte]; rfl, rfl, PayloadInputs.refl _,
        fun later => absurd later gloas, fun later => absurd later gloas⟩
  obtain ⟨parented, parentedOk, parentedKept, parentedInputs, parentedWeights, parentedHash⟩ :=
    parentedExists
  -- Before Gloas no parent payload runs.
  have parentedBefore : fork < .glamsterdam → parented = state := by
    intro early
    have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simp only [notGloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at parentedOk
    exact parentedOk.symm
  have keptP := parentedKept
  simp only [keptOf, Prod.mk.injEq] at keptP
  obtain ⟨slotP, validatorsP, -, -, rootsP, -, -, -, -, -, mixesP, lookP, -⟩ := keptP
  have headerP : parented.latestBlockHeader = state.latestBlockHeader :=
    parentedInputs.latestBlockHeader
  -- The header passes on the state after the parent payload, which keeps what it reads.
  --
  -- Before Gloas the preset bounds every count of the body, so it has a root.
  have sizedBody : SszType.Sized block.body := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact sized gloas
    · exact BeaconBlockBody.sized_of_lt (Nat.lt_of_not_le gloas) block.body
  have proposesP : getBeaconProposerIndex parented = .ok block.proposerIndex := by
    rw [getBeaconProposerIndex_congr slotP mixesP (fun _ => by rw [lookP])
      (by unfold getActiveValidatorIndicesChecked; rw [validatorsP])
      (fun _ _ => by rw [validatorsP])]
    exact honest.proposer
  have foundP : getValidator parented block.proposerIndex = .ok validator := by
    unfold getValidator
    rw [validatorsP]
    exact found
  obtain ⟨headed, headerOk⟩ := processBlockHeader_honest (honest.slot.trans slotP.symm)
    proposesP (by rw [headerP]; exact honest.parent) foundP notSlashed
    (by rw [headerP, slotP]; exact fresh) sizedBody
  have headedKept : keptOf headed = keptOf state := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    exact parentedKept
  have headedPayments : headed.builderPendingPayments = parented.builderPendingPayments := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  -- From Bellatrix the execution part passes, and keeps the same fields.
  --
  -- Before Gloas it passes by assumption.
  --
  -- From Gloas the withdrawals pass by assumption, and the bid of the block passes.
  have executedExists : ∃ executed, (if bellatrix : .bellatrix ≤ fork then
        processBlockExecution config checks engine headed block.body bellatrix
      else pure headed) = .ok executed ∧ keptOf executed = keptOf state ∧
      ∀ gloas : .glamsterdam ≤ fork,
        executed.builderPendingPayments gloas = headed.builderPendingPayments gloas := by
    by_cases bellatrix : .bellatrix ≤ fork
    · have passes : ∃ executed,
          processBlockExecution config checks engine headed block.body bellatrix = .ok executed ∧
          ∀ gloas : .glamsterdam ≤ fork,
            executed.builderPendingPayments gloas = headed.builderPendingPayments gloas := by
        by_cases gloas : .glamsterdam ≤ fork
        · obtain ⟨withdrawn, withdrawnOk⟩ := withdraws gloas parented headed
            (by simpa only [gloas, ↓reduceDIte] using parentedOk) headerOk
          -- The header and the withdrawals keep what the bid reads.
          have header := payloadInputs_processBlockHeader headerOk
          have withdrawals := payloadInputs_processWithdrawals withdrawnOk
          obtain ⟨bidded, biddedOk⟩ := processExecutionPayloadBid_honest gloas
            honest.toHonestBlockWithRequests fresh
            (withdrawals.slot.trans (header.slot.trans slotP))
            (withdrawals.blockRoots.trans (header.blockRoots.trans rootsP))
            (withdrawals.randaoMixes.trans (header.randaoMixes.trans mixesP))
            ((congrFun (withdrawals.latestBlockHash.trans header.latestBlockHash) gloas).trans
              (parentedHash gloas))
          -- The withdrawals keep the payments, and a self-built bid records none.
          refine ⟨bidded, ?_, fun _ => ?_⟩
          · simp only [processBlockExecution, gloas, ↓reduceDIte]
            exact bind_ok_iff.mpr ⟨withdrawn, withdrawnOk, biddedOk⟩
          · rw [builderPendingPayments_processExecutionPayloadBid_selfBuild biddedOk
              (honest.selfBuilt gloas).1, processWithdrawals_payments gloas withdrawnOk]
        · have early := Nat.lt_of_not_le gloas
          obtain ⟨executed, ok⟩ := executes early headed (parentedBefore early ▸ headerOk) bellatrix
          exact ⟨executed, ok, fun later => absurd later gloas⟩
      obtain ⟨executed, ok, payments⟩ := passes
      exact ⟨executed, by simp only [bellatrix, ↓reduceDIte]; exact ok,
        (keptOf_processBlockExecution ok).trans headedKept, payments⟩
    · exact ⟨headed, by simp only [bellatrix, ↓reduceDIte]; rfl, headedKept, fun _ => rfl⟩
  obtain ⟨executed, executionOk, executedKept, executedPayments⟩ := executedExists
  simp only [keptOf, Prod.mk.injEq] at executedKept
  obtain ⟨slotE, validatorsE, -, -, -, previousE, currentE, versionsE, rootE, -, mixesE, lookE,
    eth1E, votesE, indexE, startE, pendingE, slashingsE, scoresE, depositE, exitE⟩ :=
    executedKept
  -- The RANDAO reveal passes, since the execution part keeps what it reads.
  have proposes : getBeaconProposerIndex executed = .ok block.proposerIndex := by
    rw [getBeaconProposerIndex_congr slotE mixesE (fun _ => by rw [lookE])
      (by unfold getActiveValidatorIndicesChecked; rw [validatorsE])
      (fun _ _ => by rw [validatorsE])]
    exact honest.proposer
  have registered : getValidator executed block.proposerIndex = .ok validator := by
    unfold getValidator
    rw [validatorsE]
    exact found
  have epochE : getCurrentEpoch executed = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotE]
  have current : computeEpochAtSlot preset block.slot = getCurrentEpoch executed := by
    rw [epochE, honest.slot]
    rfl
  -- Before PQ the reveal is the signature of the epoch, on fields that the earlier steps keep.
  have signed : ∀ beforePq : fork < .pq, getEpochSignature config executed block key =
      .ok (block.body.randaoReveal beforePq) := by
    intro beforePq
    rw [← honest.reveal beforePq]
    unfold getEpochSignature signAtEpoch getDomain
    rw [versionsE, rootE, epochE]
  -- From PQ the reveal is the VRF proof of the slot, which the earlier steps keep.
  obtain ⟨revealed, randaoOk⟩ :=
    processRandao_ok_of_honestReveal (checks := checks) (vrfSeed := vrfSeed) nonzero proposes
      registered blsChecked pubkey (fun _ => current) signed
      (fun pq => committed pq validator found)
      (fun pq => by rw [slotE]; exact honest.vrfReveal pq)
      (fun pq => by rw [slotE]; exact inTree pq)
  have written := mixesKeptBut_processRandao randaoOk
  obtain ⟨_, revealedEq⟩ := processRandao_eq randaoOk
  have revealedPayments : revealed.builderPendingPayments = executed.builderPendingPayments := by
    rw [revealedEq]
  -- Before Heze the vote passes, since the earlier steps keep the votes.
  have votedExists : ∃ input, (if early : fork < .hegota then
      processEth1Data early revealed block.body else pure revealed) = .ok input := by
    by_cases early : fork < .hegota
    · simp only [early, ↓reduceDIte]
      refine processEth1Data_room early ?_ periodFits
      rw [revealedEq]
      show (executed.eth1DataVotes early).data.size < _
      rw [votesE]
      exact votesRoom early
    · simp only [early, ↓reduceDIte]
      exact ⟨_, rfl⟩
  obtain ⟨input, eth1Ok⟩ := votedExists
  -- The steps before the operations run in order, from the parent payload to the vote.
  have computed : stateBeforeOperations config checks engine state block = .ok input := by
    simp only [stateBeforeOperations, bind_ok_iff]
    exact ⟨parented, parentedOk, headed, headerOk, executed, executionOk, revealed, randaoOk,
      eth1Ok⟩
  -- The state after those steps is the state at which the operations start.
  have started : OperationsInput config checks engine state block input :=
    ⟨parented, headed, executed, revealed, parentedOk, headerOk, executionOk, randaoOk, eth1Ok⟩
  obtain ⟨proposer, sync, down⟩ := operationsInput_proposer apart started
  have frame := frame_operationsInput started
  -- The vote changes only the votes and the deposit contract data.
  have rest : { input with
      eth1DataVotes := revealed.eth1DataVotes, eth1Data := revealed.eth1Data } = revealed := by
    split at eth1Ok
    · exact (processEth1Data_eq eth1Ok).2.2
    · cases eth1Ok
      rfl
  -- The vote repeats the data of the state, so the data stays.
  have eth1Same : ∀ early : fork < .hegota, input.eth1Data early = state.eth1Data early := by
    intro early
    simp only [early, ↓reduceDIte] at eth1Ok
    rw [(processEth1Data_eq eth1Ok).2.1, honest.eth1 early]
    have kept : revealed.eth1Data early = state.eth1Data early := by
      rw [revealedEq]
      exact congrFun eth1E early
    rw [kept]
    split <;> rfl
  -- The RANDAO step writes only the mix of the current epoch.
  have mixes : MixesKeptBut (getCurrentEpoch state) state input := by
    intro other far
    have kept : input.randaoMixes = revealed.randaoMixes := by
      have field := congrArg BeaconState.randaoMixes rest
      exact field
    show readCircular input.randaoMixes.elements other = _
    rw [kept, written other (by rw [epochE]; exact far), mixesE]
  subst revealedEq
  refine ⟨input, computed, proposer, ?_⟩
  have validators : input.validators = state.validators :=
    (congrArg BeaconState.validators rest).trans validatorsE
  have indexI : input.eth1DepositIndex = state.eth1DepositIndex :=
    (congrArg BeaconState.eth1DepositIndex rest).trans indexE
  have startI : input.depositRequestsStartIndex = state.depositRequestsStartIndex :=
    (congrArg BeaconState.depositRequestsStartIndex rest).trans startE
  have pendingI : input.pendingDeposits = state.pendingDeposits :=
    (congrArg BeaconState.pendingDeposits rest).trans pendingE
  have slashingsI : input.slashings = state.slashings :=
    (congrArg BeaconState.slashings rest).trans slashingsE
  have scoresI : input.inactivityScores = state.inactivityScores :=
    (congrArg BeaconState.inactivityScores rest).trans scoresE
  have depositI : input.depositBalanceToConsume = state.depositBalanceToConsume :=
    (congrArg BeaconState.depositBalanceToConsume rest).trans depositE
  have exitI : input.exitBalanceToConsume = state.exitBalanceToConsume :=
    (congrArg BeaconState.exitBalanceToConsume rest).trans exitE
  refine ⟨⟨frame.slot, validators, frame.previousJustified, frame.currentJustified,
    frame.blockRoots, (congrArg BeaconState.previousEpochParticipation rest).trans previousE,
    (congrArg BeaconState.currentEpochParticipation rest).trans currentE, frame.forkVersions,
    frame.genesisValidatorsRoot, ?_, ?_, sync, ?_, ?_⟩, indexI, eth1Same, pendingI, scoresI, mixes⟩
  -- The committees read the registry and mixes that the RANDAO step does not write.
  · intro epoch low high
    have previous := getPreviousEpoch_toNat state
    have lowNat := UInt64.le_iff_toNat_le.mp low
    exact CommitteesKept.of_activeKept Iff.rfl apart
      (ActiveKept.of_validators (by rw [validators]) _) mixes high (by omega)
  -- The deposits read the deposit index, the deposit contract data and the start of requests.
  · intro early
    unfold expectedDepositCount
    rw [eth1Same early, indexI, startI]
  -- The budget reads the registry, the balances that do not rise and fields kept.
  · exact fun _ _ holds => withinBudget_kept validators frame.balancesMatch down pendingI
      slashingsI scoresI depositI exitI holds
  -- From Gloas only the parent payload writes the payments, and it empties at most one.
  · intro gloas position inside
    have paymentsI := congrArg BeaconState.builderPendingPayments rest
    rw [paymentsI, revealedPayments, executedPayments gloas, headedPayments]
    exact parentedWeights gloas position inside

/-- The steps of an honest block before its operations pass. -/
theorem stateBeforeOperations_honestBlock [LawfulSszType (BeaconBlockBody preset fork)]
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {checks : SignatureChecks} (blsChecked : fork < .pq → checks.verify = Signatures.verify)
    {state : BeaconState preset fork} {key : Signatures.SecretKey} {vrfSeed : Bytes32}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    -- An honest proposer may build the block, which from Gloas carries no parent payload request.
    (honest : HonestBlock config state key vrfSeed block)
    -- The proposer holds the public key of the secret key, and is not slashed.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      (fork < .pq → validator.pubkey = Signatures.skToPk key) ∧ validator.slashed = false)
    (committed : ∀ _ : .pq ≤ fork, ∀ validator,
      getValidator state block.proposerIndex = .ok validator →
        validator.vrfRoot = computeVrfRoot vrfSeed)
    (inTree : ∀ _ : .pq ≤ fork, state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Before Heze, the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The number of slots of a voting period fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- From Gloas, the body is sized.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas, the execution part passes after the header, with the execution layer's payload.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed)
    -- From Gloas, the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config checks state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    (noParentRequests : ∀ gloas : .glamsterdam ≤ fork, .pq ≤ fork →
      (block.body.parentExecutionRequests gloas).isEmpty gloas = true) :
    -- The steps before the operations pass, with a state `input`.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      -- The state `input` names the proposer of the block.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- From Altair, `input` agrees with the state on what the attestations read.
      AttestationReadsKept config state input := by
  obtain ⟨input, computed, proposer, kept, -⟩ := stateBeforeOperations_honestBlock_deposits
    apart blsChecked honest owned committed inTree fresh votesRoom periodFits sized executes
    withdraws noParentRequests
  exact ⟨input, computed, proposer, kept⟩

/-- From Heze the steps of a block before its operations pass, whatever builder made its bid.

The parent payload, the withdrawals and the bid must pass, three assumptions.

The state reached names the proposer.

It keeps the attestation reads and all mixes but the current of the state after the parent step. -/
theorem stateBeforeOperations_of_bidStep
    -- The block body has a lawful encoding and the fork is Heze or later.
    [LawfulSszType (BeaconBlockBody preset fork)] (heze : .hegota ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent payload, and the proposal.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    -- The engine and the fork bound for the parent payload step.
    {engine : ExecutionEngine preset fork} {gloas : .glamsterdam ≤ fork}
    -- The block is at the slot of the state.
    (slot : block.slot = state.slot)
    -- It names the proposer of that slot.
    (proposer : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- Its parent is the latest block header of the state.
    (parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- Before PQ its RANDAO reveal is the signature of the epoch of its slot by the key.
    (reveal : ∀ before : fork < .pq,
      getEpochSignature config state block key = .ok (block.body.randaoReveal before))
    -- From PQ its VRF reveal is the reveal of the slot of the state, from the seed.
    (vrfReveal : ∀ pq : .pq ≤ fork, block.body.vrfReveal pq = computeVrfProof vrfSeed state.slot)
    -- Its bid builds on the latest block hash, or on the hash of the parent bid.
    (bidParentHash : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        state.latestBlockHash gloas ∨
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash)
    -- Before PQ the reveal check uses BLS.
    (blsChecked : fork < .pq → checks.verify = Signatures.verify)
    -- The proposer is unslashed and owns the signing key or the committed VRF tree.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false ∧
      (fork < .pq → validator.pubkey = Signatures.skToPk key) ∧
      (.pq ≤ fork → validator.vrfRoot = computeVrfRoot vrfSeed))
    -- From PQ the slot lies in the VRF tree.
    (inTree : .pq ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The state holds no block at its slot yet, and the body has a root.
    (fresh : state.latestBlockHeader.slot < state.slot) (sized : SszType.Sized block.body)
    -- The parent payload step succeeds.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass on the state after the header.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- The bid passes after the withdrawals, given the slot, roots, mixes and hash it reads.
    (bidStep : ∀ headed withdrawn, processBlockHeader parented block = .ok headed →
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn →
      withdrawn.slot = state.slot → withdrawn.blockRoots = state.blockRoots →
      withdrawn.randaoMixes = state.randaoMixes →
      withdrawn.latestBlockHash gloas =
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash →
      ∃ bidded, processExecutionPayloadBid config checks withdrawn gloas
        (block.body.signedExecutionPayloadBid gloas) = .ok bidded) :
    -- The steps before the operations succeed.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      -- The proposer remains the same.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- The operations read the fields of the state after the payload.
      AttestationReadsKept config parented input ∧
      -- Only the current mix can differ.
      MixesKeptBut (getCurrentEpoch parented) parented input := by
  obtain ⟨validator, found, notSlashed, pubkey, committedSeed⟩ := owned
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  have nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero
    rw [zero] at apart
    simp at apart
  -- The parent payload keeps what the header, the bid and the RANDAO step read.
  have inputsP := payloadInputs_processParentExecutionPayload paid
  have slotP : parented.slot = state.slot := inputsP.slot
  have headerP : parented.latestBlockHeader = state.latestBlockHeader := inputsP.latestBlockHeader
  have proposerP := getBeaconProposerIndex_processParentExecutionPayload paid
  -- The requests keep the slashed flag and the VRF root of the proposer.
  obtain ⟨validatorP, foundP, slashedP, rootP, -⟩ :=
    signingRecordsKept_processParentExecutionPayload paid _ validator
      (getValidator_eq_ok_iff.mp found)
  have registeredP : getValidator parented block.proposerIndex = .ok validatorP :=
    getValidator_eq_ok_iff.mpr foundP
  obtain ⟨headed, headerOk⟩ := processBlockHeader_honest (slot.trans slotP.symm)
    (by rw [proposerP]; exact proposer) (by rw [headerP]; exact parent) registeredP
    (by rw [slashedP]; exact notSlashed) (by rw [headerP, slotP]; exact fresh) sized
  -- A full parent records the hash of its bid, on which the bid of the block builds.
  have hashP : parented.latestBlockHash gloas =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
    rcases processParentExecutionPayload_ok paid with ⟨empty, -, rfl⟩ |
      ⟨full, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩
    · exact (bidParentHash.resolve_right empty).symm
    · exact full.symm
  -- The withdrawals pass by assumption, and keep with the header what the bid reads.
  obtain ⟨withdrawn, withdrawnOk⟩ := withdraws headed headerOk
  have header := payloadInputs_processBlockHeader headerOk
  have withdrawals := payloadInputs_processWithdrawals withdrawnOk
  obtain ⟨bidded, biddedOk⟩ := bidStep headed withdrawn headerOk withdrawnOk
    (withdrawals.slot.trans (header.slot.trans slotP))
    (withdrawals.blockRoots.trans (header.blockRoots.trans inputsP.blockRoots))
    (withdrawals.randaoMixes.trans (header.randaoMixes.trans inputsP.randaoMixes))
    ((congrFun (withdrawals.latestBlockHash.trans header.latestBlockHash) gloas).trans hashP)
  have executionOk : processBlockExecution config checks engine headed block.body bellatrix =
      .ok bidded := by
    simp only [processBlockExecution, gloas, ↓reduceDIte]
    exact bind_ok_iff.mpr ⟨withdrawn, withdrawnOk, biddedOk⟩
  have keptE : keptOf bidded = keptOf parented := by
    rw [keptOf_processBlockExecution executionOk]
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  simp only [keptOf, Prod.mk.injEq] at keptE
  obtain ⟨slotE, validatorsE, previousJustifiedE, currentJustifiedE, rootsE, previousE, currentE,
    versionsE, genesisE, syncE, mixesE, lookE, -, -, -, -, pendingE, slashingsE, scoresE, depositE,
    exitE⟩ := keptE
  -- The header and the bid keep the proposer and its record after the parent step.
  have proposesE : getBeaconProposerIndex bidded = .ok block.proposerIndex := by
    rw [getBeaconProposerIndex_congr slotE mixesE (fun _ => by rw [lookE])
      (by unfold getActiveValidatorIndicesChecked; rw [validatorsE])
      (fun _ _ => by rw [validatorsE]), proposerP]
    exact proposer
  have registeredE : getValidator bidded block.proposerIndex = .ok validatorP := by
    rw [getValidator_of_validators_eq validatorsE]
    exact registeredP
  -- A request can change the proposer record but keeps its BLS key at the same index.
  have frameP := frame_processParentExecutionPayload paid
  obtain ⟨other, otherOk, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
    frameP.pubkeysPrefix (getValidator_eq_ok_iff.mp found)
  have same : validatorP = other := Option.some.inj (foundP.symm.trans otherOk)
  have current : getCurrentEpoch bidded = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotE, slotP]
  -- Both states use the same signing domain for the epoch of the block.
  have signed : ∀ before : fork < .pq, getEpochSignature config bidded block key =
      .ok (block.body.randaoReveal before) := by
    intro before
    rw [← reveal before]
    unfold getEpochSignature signAtEpoch getDomain
    rw [versionsE, genesisE, frameP.forkVersions, frameP.genesisValidatorsRoot, current]
  obtain ⟨revealed, randaoOk⟩ := processRandao_ok_of_honestReveal (checks := checks)
    (key := key) (vrfSeed := vrfSeed) nonzero proposesE registeredE blsChecked
    (fun before => by rw [same, sameKey, pubkey before])
    (fun _ => by rw [current, slot]; rfl) signed
    (fun pq => rootP.trans (committedSeed pq))
    (fun pq => by rw [slotE, slotP]; exact vrfReveal pq)
    (fun pq => by rw [slotE, slotP]; exact inTree pq)
  -- From Heze no vote on the deposit contract runs.
  have notEarly : ¬ fork < .hegota := fun early => absurd heze (Nat.not_le_of_lt early)
  have computed : stateBeforeOperations config checks engine state block = .ok revealed := by
    simp only [stateBeforeOperations, bind_ok_iff, gloas, bellatrix, notEarly, ↓reduceDIte]
    exact ⟨parented, paid, headed, headerOk, bidded, executionOk, revealed, randaoOk, rfl⟩
  have started : OperationsInput config checks engine state block revealed :=
    ⟨parented, headed, bidded, revealed, by simp only [gloas, ↓reduceDIte]; exact paid, headerOk,
      by simp only [bellatrix, ↓reduceDIte]; exact executionOk, randaoOk,
      by simp only [notEarly, ↓reduceDIte]; rfl⟩
  obtain ⟨proposes, -, -⟩ := operationsInput_proposer apart started
  -- The RANDAO step writes only the mix of the current epoch.
  obtain ⟨_, revealedEq⟩ := processRandao_eq randaoOk
  have written := mixesKeptBut_processRandao randaoOk
  have epochE : getCurrentEpoch bidded = getCurrentEpoch parented := by
    unfold getCurrentEpoch
    rw [slotE]
  have mixes : MixesKeptBut (getCurrentEpoch parented) parented revealed := by
    intro other far
    rw [written other (by rw [epochE]; exact far), mixesE]
  have validators : revealed.validators = parented.validators := by
    rw [revealedEq]
    exact validatorsE
  refine ⟨revealed, computed, proposes, ⟨by rw [revealedEq]; exact slotE, validators,
    by rw [revealedEq]; exact previousJustifiedE, by rw [revealedEq]; exact currentJustifiedE,
    by rw [revealedEq]; exact rootsE, by rw [revealedEq]; exact previousE,
    by rw [revealedEq]; exact currentE, by rw [revealedEq]; exact versionsE,
    by rw [revealedEq]; exact genesisE, ?_, fun before => absurd heze (Nat.not_le_of_lt before),
    by rw [revealedEq]; exact syncE, ?_, ?_⟩, mixes⟩
  -- The committees read the registry and the mixes that the RANDAO step does not write.
  · intro epoch low high
    have previous := getPreviousEpoch_toNat parented
    have lowNat := UInt64.le_iff_toNat_le.mp low
    exact CommitteesKept.of_activeKept Iff.rfl apart
      (ActiveKept.of_validators (by rw [validators]) _) mixes high (by omega)
  -- The budget reads the registry, the balances that do not rise and fields kept.
  · intro budget scoreBound holds
    refine withinBudget_kept validators (fun matched => (frame_processRandao randaoOk).balancesMatch
        ((frame_processBlockExecution executionOk).balancesMatch
          ((frame_processBlockHeader headerOk).balancesMatch matched)))
      (fun index earlier atParented => ?_) (by rw [revealedEq]; exact pendingE)
      (by rw [revealedEq]; exact slashingsE) (by rw [revealedEq]; exact scoresE)
      (by rw [revealedEq]; exact depositE) (by rw [revealedEq]; exact exitE) holds
    -- The header and the RANDAO step keep the balances, and the execution part lowers them.
    have headedBalances : headed.balances = parented.balances := by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
      rfl
    obtain ⟨later, atBidded, lower⟩ := (down_processBlockExecution (index := index) executionOk).1
      earlier (by rw [headedBalances]; exact atParented)
    exact ⟨later, by rw [revealedEq]; exact atBidded, lower⟩
  -- The header, the withdrawals and the RANDAO step write no payment, and the bid adds no weight.
  · intro gloas' position inside
    have withdrawnPayments := processWithdrawals_payments gloas withdrawnOk
    have headedPayments : headed.builderPendingPayments = parented.builderPendingPayments := by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
      rfl
    have same :
        withdrawn.builderPendingPayments gloas' = parented.builderPendingPayments gloas' := by
      rw [withdrawnPayments, headedPayments]
    rw [revealedEq, ← same]
    -- A bid writes at most one payment, of no weight.
    have written := paymentAt_processExecutionPayloadBid biddedOk position
    rw [paymentAt_of_lt inside, paymentAt_of_lt inside] at written
    rcases written with kept | ⟨-, zero⟩
    · rw [kept]
    · rw [zero]
      exact Nat.zero_le _

/-- From Heze the steps of a self-built block before its operations pass after any parent payload.

That payload must pass, and so must the withdrawals after it, two assumptions.

The state they reach names the proposer.

It agrees with the state after the parent payload on what the attestations read.

Its mixes are those of that state, but for the mix of the current epoch. -/
theorem stateBeforeOperations_honestBlockWithRequests
    -- The block body has a lawful encoding and the fork is Heze or later.
    [LawfulSszType (BeaconBlockBody preset fork)] (heze : .hegota ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent payload, and the proposal.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    -- The engine and the fork bound for the parent payload step.
    {engine : ExecutionEngine preset fork} {gloas : .glamsterdam ≤ fork}
    -- The block is one that an honest proposer may build at the slot of the state.
    (honest : HonestBlockWithRequests config state key vrfSeed block)
    -- Before PQ the reveal check uses BLS.
    (blsChecked : fork < .pq → checks.verify = Signatures.verify)
    -- The proposer is unslashed and owns the signing key or the committed VRF tree.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false ∧
      (fork < .pq → validator.pubkey = Signatures.skToPk key) ∧
      (.pq ≤ fork → validator.vrfRoot = computeVrfRoot vrfSeed))
    -- From PQ the slot lies in the VRF tree.
    (inTree : .pq ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The state holds no block at its slot yet, and the body has a root.
    (fresh : state.latestBlockHeader.slot < state.slot) (sized : SszType.Sized block.body)
    -- The parent payload step succeeds.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass on the state after the header.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) :
    -- The steps before the operations succeed.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      -- The proposer remains the same.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- The operations read the fields of the state after the payload.
      AttestationReadsKept config parented input ∧
      -- Only the current mix can differ.
      MixesKeptBut (getCurrentEpoch parented) parented input := by
  -- A self-built bid passes on any state with the slot, roots, mixes and hash it reads.
  exact stateBeforeOperations_of_bidStep heze apart honest.slot honest.proposer honest.parent
    honest.reveal honest.vrfReveal (honest.bidParentHash gloas) blsChecked owned inTree fresh sized
    paid withdraws fun _ _ _ _ slot roots mixes hash =>
      processExecutionPayloadBid_honest gloas honest fresh slot roots mixes hash

/-- From PQ the steps of an honest block before its operations pass after any parent payload.

That payload must pass, and so must the withdrawals after it, two assumptions.

The state they reach names the proposer.

It agrees with the state after the parent payload on what the attestations read.

Its mixes are those of that state, but for the mix of the current epoch. -/
theorem stateBeforeOperations_honestBlock_of_pq_le [LawfulSszType (BeaconBlockBody preset fork)]
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent step, and the block inputs.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    -- The engine and the fork bound for the parent payload step.
    {engine : ExecutionEngine preset fork} {gloas : .glamsterdam ≤ fork}
    -- The proposer builds the block at the slot of the state.
    (honest : HonestBlock config state key vrfSeed block)
    -- The proposer is not slashed and holds the root of the VRF tree of the seed.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false ∧ validator.vrfRoot = computeVrfRoot vrfSeed)
    -- From PQ the slot lies inside the VRF tree.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The slot comes after that of the latest header.
    (fresh : state.latestBlockHeader.slot < state.slot) (sized : SszType.Sized block.body)
    -- The parent payload step succeeds.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass on the state after the header.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) :
    -- The steps before the operations succeed.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      -- The state still names the proposer.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- The attestation inputs agree with those after the parent step.
      AttestationReadsKept config parented input ∧
      -- Only the mix of the current epoch can change.
      MixesKeptBut (getCurrentEpoch parented) parented input := by
  obtain ⟨validator, found, clear, root⟩ := owned
  have late : ¬ fork < .pq := Nat.not_lt.mpr pq
  exact stateBeforeOperations_honestBlockWithRequests (Nat.le_trans (by decide) pq)
    apart honest.toHonestBlockWithRequests (fun early => absurd early late)
    ⟨validator, found, clear, fun early => absurd early late, fun _ => root⟩
    (fun _ => inTree) fresh sized paid withdraws

/-! ## The bid of an external builder from PQ -/

/-- A checked bid with a positive value passes its step and writes the payment and the bid. -/
private theorem processExecutionPayloadBid_ok_of_pos
    {checks : SignatureChecks} {state : BeaconState preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {gloas : .glamsterdam ≤ fork}
    {proposer : ValidatorIndex} {position : Fin (2 * preset.SLOTS_PER_EPOCH.toNat)}
    (checked : checkExecutionPayloadBid config checks state gloas signed = .ok ())
    (paid : 0 < signed.message.value)
    (proposerOk : getBeaconProposerIndex state = .ok proposer)
    (positionOk : bidPaymentPosition preset signed.message.slot = .ok position) :
    processExecutionPayloadBid config checks state gloas signed = .ok { state with
      builderPendingPayments := fun _ => (state.builderPendingPayments gloas).set
        (position : Nat) (bidPayment signed.message proposer) position.isLt
      latestExecutionPayloadBid := fun _ => signed.message } := by
  have recordOk : recordBidPayment state gloas signed.message = .ok { state with
      builderPendingPayments := fun _ => (state.builderPendingPayments gloas).set
        (position : Nat) (bidPayment signed.message proposer) } := by
    simp only [recordBidPayment, paid, ↓reduceIte, proposerOk, liftAccessor, Except.mapError,
      positionOk, bind, Except.bind, pure, Except.pure]
  unfold processExecutionPayloadBid
  rw [checked, ok_bind, recordOk, ok_bind]
  rfl

/-- A checked bid with no value passes its step and writes only the latest bid. -/
private theorem processExecutionPayloadBid_ok_of_not_pos
    {checks : SignatureChecks} {state : BeaconState preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {gloas : .glamsterdam ≤ fork}
    (checked : checkExecutionPayloadBid config checks state gloas signed = .ok ())
    (notPaid : ¬0 < signed.message.value) :
    processExecutionPayloadBid config checks state gloas signed =
      .ok { state with latestExecutionPayloadBid := fun _ => signed.message } := by
  have recordOk : recordBidPayment state gloas signed.message = .ok state := by
    simp only [recordBidPayment, notPaid, ↓reduceIte, pure, Except.pure]
  unfold processExecutionPayloadBid
  rw [checked, ok_bind, recordOk, ok_bind]
  rfl

open Cryptography.Xmss in
/-- From PQ, a bid of an external builder signed with leanXMSS passes its step.

The builder's leanXMSS key must accept the signatures of the secret key at the leaf used.

The state after the bid keeps what the attestations of a block read. -/
theorem processExecutionPayloadBid_exists_ok_of_xmssSign
    {checks : SignatureChecks} {prover : XMSSProver}
    (gloas : .glamsterdam ≤ fork) (pq : .pq ≤ fork)
    {signerFork : Base.Fork} {signer : BeaconState preset signerFork}
    {state : BeaconState preset fork} {signed : SignedExecutionPayloadBid preset fork}
    {xmssKey : Bytes32} {leaf : UInt64} {builder : Builder}
    (notSelf : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD)
    (nonzeroSlots : preset.SLOTS_PER_EPOCH ≠ 0)
    (registered : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    (version : builder.version = PAYLOAD_BUILDER_VERSION)
    (covered :
      canBuilderCoverBid state gloas signed.message.builderIndex signed.message.value = .ok true)
    (keyPair : ∀ root,
      checks.xmss.verify builder.xmssPubkey root (prover.sign xmssKey leaf root) = true)
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    (scheduled : state.forkVersions.versionAt (getCurrentEpoch state) =
      config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
    (signedBy : getExecutionPayloadBidXmssSignature config signer prover signed.message
      xmssKey leaf = .ok (signed.xmssSignature pq))
    (blobs : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    (slotEq : signed.message.slot = state.slot)
    (afterGenesis : GENESIS_SLOT < state.slot)
    (parentHash : signed.message.parentBlockHash = state.latestBlockHash gloas)
    (freshHash : signed.message.blockHash ≠ signed.message.parentBlockHash)
    (parentRoot : getBlockRootAtSlot state (state.slot - 1) = .ok signed.message.parentBlockRoot)
    (randao : getRandaoMix state (getCurrentEpoch state) = .ok signed.message.prevRandao) :
    ∃ after, processExecutionPayloadBid config checks state gloas signed = .ok after ∧
      AttestationReadsKept config state after := by
  -- The leanXMSS signature of the builder at the given leaf passes the signature check of the bid.
  have verified : verifyExecutionPayloadBidSignature config checks state gloas signed = .ok true :=
    verifyExecutionPayloadBidSignature_of_xmssSign gloas pq registered keyPair chain scheduled
      signedBy
  -- Its builder is not the self-build index, so every check of an external builder holds.
  have checked : checkExecutionPayloadBid config checks state gloas signed = .ok () := by
    rw [checkExecutionPayloadBid_ok_iff]
    refine ⟨?_, blobs, slotEq, afterGenesis, parentHash, freshHash, parentRoot, randao⟩
    unfold checkBidBuilder
    simp only [notSelf, ↓reduceIte, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, exists_const]
    exact ⟨true, active, rfl, builder, registered, version, true, covered, rfl, true, verified,
      rfl⟩
  by_cases paid : 0 < signed.message.value
  · -- From Fulu, a nonzero number of slots per epoch gives the proposer of the slot.
    have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
    obtain ⟨proposer, proposerOk⟩ : ∃ proposer, getBeaconProposerIndex state = .ok proposer := by
      simp only [getBeaconProposerIndex, fulu, nonzeroSlots, dite_true, dite_false]
      exact ⟨_, rfl⟩
    -- A positive bid records a pending payment of weight zero at the position of the slot.
    have positionExists : ∃ position : Fin (2 * preset.SLOTS_PER_EPOCH.toNat),
        bidPaymentPosition preset signed.message.slot = .ok position := by
      unfold bidPaymentPosition
      rw [dite_eq_right nonzeroSlots]
      exact ⟨_, rfl⟩
    obtain ⟨position, positionOk⟩ := positionExists
    refine ⟨{ state with
      builderPendingPayments := fun _ => (state.builderPendingPayments gloas).set
        (position : Nat) (bidPayment signed.message proposer) position.isLt,
      latestExecutionPayloadBid := fun _ => signed.message },
      processExecutionPayloadBid_ok_of_pos checked paid proposerOk positionOk, ?_⟩
    -- Only the pending payments and the latest bid change, and the new payment has weight zero.
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun epoch _ _ => CommitteesKept.of_eq Iff.rfl rfl rfl epoch,
      fun _ => rfl, rfl, fun _ _ holds => ⟨by
        unfold BeaconState.RegistryWithinLimit
        exact holds.within,
        holds.matched, holds.capped, holds.funded, holds.slashed, holds.scored, holds.carried⟩,
      fun _ index inside => ?_⟩
    by_cases same : (position : Nat) = index
    · subst same
      rw [RootedVector.getElem_set_self, (bidPayment_withdrawal signed.message proposer).2.1]
      exact Nat.zero_le _
    · simp only [RootedVector.getElem_set_ne _ (bidPayment signed.message proposer)
        position.isLt inside same, Nat.le_refl]
  · -- A bid with no value leaves the pending payments unchanged.
    refine ⟨{ state with latestExecutionPayloadBid := fun _ => signed.message },
      processExecutionPayloadBid_ok_of_not_pos checked paid, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, fun epoch _ _ => CommitteesKept.of_eq Iff.rfl rfl rfl epoch,
      fun _ => rfl, rfl, fun _ _ holds => ⟨by
        unfold BeaconState.RegistryWithinLimit
        exact holds.within,
        holds.matched, holds.capped, holds.funded, holds.slashed, holds.scored, holds.carried⟩,
      fun _ _ _ => Nat.le_refl _⟩

end EthLib.Consensus
