module

public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Transition.StateTransition
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.MixesKept
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: the block of an honest proposer passes the steps before its operations

The steps of a block that an honest proposer may build pass, up to its operations.

From Gloas they include the parent payload and the bid of the block.

From Altair, the state they reach agrees with the first on what the attestations read.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- A block that an honest proposer may build at the slot of a state, with its secret key.

Each of its fields is a choice that an honest proposer may make, with two restrictions of the model.

It carries as many deposits as are due, and leaves out each operation it need not carry.

Its graffiti and its attestations are free.

Before Gloas its payload and its blob commitments are free too.

The content of its deposits is not fixed here either.

From Gloas its bid builds on the parent payload or on the payload before it.

Which one is the call of the fork choice, which is not modelled here.

The restrictions are these, both from Gloas:

- The proposer builds its own payload, so a bid of another builder is not covered.
- The block carries no request of the parent payload.
  On a full parent, that parent payload must then have had no request.
  A full parent with requests is not covered. -/
structure HonestBlock (config : Config) (state : BeaconState preset fork)
    (key : Signatures.SecretKey) (block : BeaconBlock preset fork) : Prop where
  /-- The block is at the slot of the state. -/
  slot : block.slot = state.slot
  /-- It names the proposer of that slot. -/
  proposer : getBeaconProposerIndex state = .ok block.proposerIndex
  /-- Its parent is the latest block header of the state. -/
  parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot
  /-- Its RANDAO reveal is the signature of the epoch of its slot by the key. -/
  reveal : getEpochSignature config state block key = .ok block.body.randaoReveal
  /-- Before Heze it repeats the vote on the deposit contract that the state already holds. -/
  eth1 : ∀ before : fork < .heze, block.body.eth1Data before = state.eth1Data before
  /-- It carries no proposer slashing. -/
  proposerSlashings : block.body.proposerSlashings.data = #[]
  /-- It carries no attester slashing. -/
  attesterSlashings : block.body.attesterSlashings.data = #[]
  /-- Before Heze it carries as many deposits as the state expects. -/
  deposits : ∀ before : fork < .heze,
    expectedDepositCount state before = .ok (block.body.deposits before).data.size
  /-- It carries no voluntary exit. -/
  voluntaryExits : block.body.voluntaryExits.data = #[]
  /-- From Capella it carries no change of withdrawal credentials. -/
  changes : ∀ capella : .shapella ≤ fork, (block.body.blsToExecutionChanges capella).data = #[]
  /-- From Electra to Fulu it carries no request of the execution layer. -/
  requests : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
    (block.body.executionRequests electra).deposits.data = #[] ∧
      (block.body.executionRequests electra).withdrawals.data = #[] ∧
      (block.body.executionRequests electra).consolidations.data = #[]
  /-- From Altair its sync aggregate sets no bit. -/
  syncBits : ∀ altair : .altair ≤ fork,
    ∀ bit ∈ (block.body.syncAggregate altair).syncCommitteeBits.bits.toList, bit = false
  /-- From Altair its sync aggregate carries the signature of the point at infinity. -/
  syncSignature : ∀ altair : .altair ≤ fork,
    (block.body.syncAggregate altair).syncCommitteeSignature = Signatures.G2_POINT_AT_INFINITY
  /-- From Gloas the proposer builds its own payload: its bid names the reserved builder index.

  It has no value, and its signature is the point at infinity. -/
  selfBuilt : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.builderIndex = BUILDER_INDEX_SELF_BUILD ∧
      (block.body.signedExecutionPayloadBid gloas).message.value = 0 ∧
      (block.body.signedExecutionPayloadBid gloas).signature = Signatures.G2_POINT_AT_INFINITY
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

  From Heze, those of a parent before the fork epoch have the form of Gloas. -/
  parentRequestsRoot : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash →
      parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
        (block.body.parentExecutionRequests gloas) =
        .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot
  /-- From Gloas it carries no request of the parent payload, a restriction of the model.

  With the root above, a full parent must then have a payload with no request. -/
  parentRequests : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.parentExecutionRequests gloas).isEmpty gloas = true
  /-- From Gloas it carries no payload attestation. -/
  payloadAttestations : ∀ gloas : .glamsterdam ≤ fork,
    (block.body.payloadAttestations gloas).data = #[]

/-- From Fulu, an honest block carries no deposit of the deposit contract. -/
theorem HonestBlock.deposits_eq_empty_of_fusaka {config : Config}
    {state : BeaconState preset fork} {key : Signatures.SecretKey}
    {block : BeaconBlock preset fork} (honest : HonestBlock config state key block)
    (fulu : .fusaka ≤ fork) (before : fork < .heze) :
    (block.body.deposits before).data = #[] := by
  -- From Fulu the state expects no deposit, and the block carries as many as it expects.
  have expected := honest.deposits before
  rw [expectedDepositCount_of_fusaka fulu, Except.ok.injEq] at expected
  exact Array.eq_empty_of_size_eq_zero expected.symm

/-- Two states agree on what the attestations of a block read from Altair, and on its deposits.

Every budget that bounds the first state bounds the second. -/
structure AttestationReadsKept (state input : BeaconState preset fork) : Prop where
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
    CommitteesKept epoch state input
  /-- Before Heze, the number of deposits that a block must carry is the same. -/
  deposits : ∀ before : fork < .heze,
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
    state.depositBalanceToConsume, state.exitBalanceToConsume, state.earliestExitEpoch)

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

/-- The payment of the parent's builder gains no weight: it empties at most one payment. -/
private theorem settleParentPayment_weight_le {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (computed : settleParentPayment state gloas = .ok after)
    (index : Nat) (inRange : index < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    (after.builderPendingPayments gloas)[index].weight.toNat ≤
      (state.builderPendingPayments gloas)[index].weight.toNat := by
  by_cases other : (parentPaymentPosition state).map UInt64.toNat ≠ some index
  · rw [settleParentPayment_payments computed index inRange other]
  · -- The settled payment becomes the payment of no bid, of weight 0.
    have same := Classical.not_not.mp other
    unfold settleParentPayment at computed
    split at computed
    · rename_i position settled
      obtain ⟨inside, payments, _⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp computed)
      rw [settled] at same
      simp only [Option.map_some, Option.some.injEq] at same
      subst same
      simp only [payments, Serialization.Ssz.RootedVector.getElem_set_self]
      exact Nat.zero_le _
    · rename_i none
      rw [none] at same
      cases same

/-- From Gloas the parent payload of an honest block passes, and keeps what later steps read. -/
private theorem processParentExecutionPayload_honest
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {state : BeaconState preset fork} {key : Signatures.SecretKey}
    -- The block is one that an honest proposer may build at the slot of the state.
    {block : BeaconBlock preset fork} (honest : HonestBlock config state key block) :
    -- The parent payload passes, with a state `parented`.
    ∃ parented, processParentExecutionPayload config .bls state gloas block.body = .ok parented ∧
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
  · exact ⟨state, processParentExecutionPayload_of_empty empty (honest.parentRequests gloas),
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
  obtain ⟨deposits, withdrawals, consolidations, builderDeposits, exits⟩ :=
    ExecutionRequests.isEmpty_iff.mp (honest.parentRequests gloas)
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
      ensure, deposits, withdrawals, consolidations, builderDeposits, exits,
      Array.foldlM_empty, Array.size_empty, settledOk, liftAccessor, writeCircular,
      sphr, ↓reduceDIte, Except.mapError, bind, Except.bind, pure, Except.pure,
      processParentPqRegistrations_of_pqCount_eq_zero exits.2]
  · show keptOf settled = keptOf state
    rw [settledEq]
    rfl
  · exact ⟨settledInputs.slot, settledInputs.genesisTime, settledInputs.randaoMixes,
      settledInputs.blockRoots, settledInputs.latestExecutionPayloadHeader,
      settledInputs.latestBlockHeader, rfl, settledInputs.latestExecutionPayloadBid,
      settledInputs.proposerLookahead⟩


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
private theorem processExecutionPayloadBid_honest
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {state current : BeaconState preset fork} {key : Signatures.SecretKey}
    -- The block is one that an honest proposer may build at the slot of `state`.
    {block : BeaconBlock preset fork} (honest : HonestBlock config state key block)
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
    ∃ bidded, processExecutionPayloadBid config .bls current gloas
      (block.body.signedExecutionPayloadBid gloas) = .ok bidded := by
  obtain ⟨builder, value, signature⟩ := honest.selfBuilt gloas
  have epoch : getCurrentEpoch current = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slot]
  -- Each check of the bid holds by a field of the block, on the fields that the state keeps.
  have checked : checkExecutionPayloadBid config .bls current gloas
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

/-- The RANDAO reveal of the proposer passes, when the ring of mixes is not empty. -/
private theorem processRandao_honest {state : BeaconState preset fork}
    {block : BeaconBlock preset fork} {key : Signatures.SecretKey}
    {proposerIndex : ValidatorIndex} {proposer : Validator}
    -- The ring of mixes is not empty.
    (nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0)
    -- The proposer of the state is the validator index `proposerIndex`.
    (proposes : getBeaconProposerIndex state = .ok proposerIndex)
    -- The registry holds the validator `proposer` at that index.
    (registered : getValidator state proposerIndex = .ok proposer)
    -- The proposer has the public key of the secret key.
    (owned : proposer.pubkey = Signatures.skToPk key)
    -- The block is for a slot of the current epoch.
    (current : computeEpochAtSlot preset block.slot = getCurrentEpoch state)
    -- The reveal is the signature of the epoch with the secret key.
    (signedBy : getEpochSignature config state block key = .ok block.body.randaoReveal) :
    -- The reveal passes.
    ∃ after, processRandao config .bls state block.body = .ok after := by
  unfold getEpochSignature at signedBy
  simp only [current] at signedBy
  -- Split the signature with its lemma, so the kernel never evaluates it.
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signAtEpoch_verifies signedBy
  have domainDefault : getDomain config state DOMAIN_RANDAO = .ok domain := domained
  unfold processRandao getRandaoMix readCircular writeCircularRooted
  simp only [liftAccessor, liftSsz, proposes, registered, domainDefault, rooted, Except.mapError,
    bind, Except.bind, pure, Except.pure, owned, SignatureChecks.bls, verifies, ensure,
    ↓reduceIte, nonzero, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- The vote on the deposit contract passes when the votes leave room for one more. -/
private theorem processEth1Data_room (before : fork < .heze) {state : BeaconState preset fork}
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

/-- The steps of an honest block before its operations pass, and keep the deposit reads.

They pass too when the block carries other attester slashings.

Those steps hash the slashings but never check them. -/
theorem stateBeforeOperations_honestBlock_deposits
    -- The encoding of a block body is lawful.
    [LawfulSszType (BeaconBlockBody preset fork)]
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {state : BeaconState preset fork} {key : Signatures.SecretKey}
    {block carrying : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    {slashings : AttesterSlashings preset fork}
    -- An honest proposer may build the block, which from Gloas carries no parent payload request.
    (honest : HonestBlock config state key block)
    -- The block `carrying` that runs is that block with the list `slashings` of attester slashings.
    (same : carrying = { block with body := { block.body with attesterSlashings := slashings } })
    -- The proposer holds the public key of the secret key, and is not slashed.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.pubkey = Signatures.skToPk key ∧ validator.slashed = false)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Before Heze, the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .heze, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The number of slots of a voting period fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- From Gloas, the body of the running block is sized.
    (sized : .glamsterdam ≤ fork → SszType.Sized carrying.body)
    -- Before Gloas, the execution part of the running block passes after its header, an assumption.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state carrying = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config .bls engine headed carrying.body bellatrix = .ok executed)
    -- From Gloas, the withdrawals of the running block pass after its parent payload and header.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config .bls state gloas carrying.body = .ok parented →
      processBlockHeader parented carrying = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) :
    -- The steps before the operations pass, with a state `input`.
    ∃ input, stateBeforeOperations config .bls engine state carrying = .ok input ∧
      -- The state `input` names the proposer of the block.
      getBeaconProposerIndex input = .ok carrying.proposerIndex ∧
      -- From Altair, `input` agrees with the state on what the attestations read.
      AttestationReadsKept state input ∧
      -- The state `input` keeps the next deposit index.
      input.eth1DepositIndex = state.eth1DepositIndex ∧
      -- Before Heze, `input` keeps the deposit contract data.
      (∀ before : fork < .heze, input.eth1Data before = state.eth1Data before) ∧
      -- The state `input` keeps the pending deposits.
      input.pendingDeposits = state.pendingDeposits ∧
      -- The state `input` keeps the inactivity scores.
      input.inactivityScores = state.inactivityScores ∧
      -- The state `input` keeps the earliest exit epoch.
      input.earliestExitEpoch = state.earliestExitEpoch := by
  subst same
  set carrying : BeaconBlock preset fork :=
    { block with body := { block.body with attesterSlashings := slashings } }
  obtain ⟨validator, found, pubkey, notSlashed⟩ := owned
  have nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero
    rw [zero] at apart
    simp at apart
  -- From Gloas the parent payload passes first, and keeps the fields that the later steps read.
  have parentedExists : ∃ parented, (if gloas : .glamsterdam ≤ fork then
        processParentExecutionPayload config .bls state gloas carrying.body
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
        processParentExecutionPayload_honest gloas honest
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
  have sizedBody : SszType.Sized carrying.body := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact sized gloas
    · exact BeaconBlockBody.sized_of_lt (Nat.lt_of_not_le gloas) carrying.body
  have proposesP : getBeaconProposerIndex parented = .ok block.proposerIndex := by
    rw [getBeaconProposerIndex_congr slotP mixesP (fun _ => by rw [lookP])
      (by unfold getActiveValidatorIndicesChecked; rw [validatorsP])
      (fun _ _ => by rw [validatorsP])]
    exact honest.proposer
  have foundP : getValidator parented block.proposerIndex = .ok validator := by
    unfold getValidator
    rw [validatorsP]
    exact found
  obtain ⟨headed, headerOk⟩ := processBlockHeader_honest (block := carrying)
    (honest.slot.trans slotP.symm) proposesP (by rw [headerP]; exact honest.parent) foundP
    notSlashed (by rw [headerP, slotP]; exact fresh) sizedBody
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
        processBlockExecution config .bls engine headed carrying.body bellatrix
      else pure headed) = .ok executed ∧ keptOf executed = keptOf state ∧
      ∀ gloas : .glamsterdam ≤ fork,
        executed.builderPendingPayments gloas = headed.builderPendingPayments gloas := by
    by_cases bellatrix : .bellatrix ≤ fork
    · have passes : ∃ executed,
          processBlockExecution config .bls engine headed carrying.body bellatrix = .ok executed ∧
          ∀ gloas : .glamsterdam ≤ fork,
            executed.builderPendingPayments gloas = headed.builderPendingPayments gloas := by
        by_cases gloas : .glamsterdam ≤ fork
        · obtain ⟨withdrawn, withdrawnOk⟩ := withdraws gloas parented headed
            (by simpa only [gloas, ↓reduceDIte] using parentedOk) headerOk
          -- The header and the withdrawals keep what the bid reads.
          have header := payloadInputs_processBlockHeader headerOk
          have withdrawals := payloadInputs_processWithdrawals withdrawnOk
          obtain ⟨bidded, biddedOk⟩ := processExecutionPayloadBid_honest gloas honest fresh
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
    eth1E, votesE, indexE, startE, pendingE, slashingsE, scoresE, depositE, exitE, earliestE⟩ :=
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
  have signed : getEpochSignature config executed block key = .ok block.body.randaoReveal := by
    rw [← honest.reveal]
    unfold getEpochSignature signAtEpoch getDomain
    rw [versionsE, rootE, epochE]
  obtain ⟨revealed, randaoOk⟩ :=
    processRandao_honest nonzero proposes registered pubkey current signed
  have written := mixesKeptBut_processRandao randaoOk
  obtain ⟨_, revealedEq⟩ := processRandao_eq randaoOk
  have revealedPayments : revealed.builderPendingPayments = executed.builderPendingPayments := by
    rw [revealedEq]
  -- The vote passes, since the earlier steps keep the votes.
  have votedExists : ∃ input, (if before : fork < .heze then
      processEth1Data before revealed carrying.body else pure revealed) = .ok input := by
    by_cases before : fork < .heze
    · simp only [before, ↓reduceDIte]
      refine processEth1Data_room before ?_ periodFits
      rw [revealedEq]
      show (executed.eth1DataVotes before).data.size < _
      rw [votesE]
      exact votesRoom before
    · simp only [before, ↓reduceDIte]
      exact ⟨_, rfl⟩
  obtain ⟨input, eth1Ok⟩ := votedExists
  -- The steps before the operations run in order, from the parent payload to the vote.
  have computed : stateBeforeOperations config .bls engine state carrying = .ok input := by
    simp only [stateBeforeOperations, bind_ok_iff]
    exact ⟨parented, parentedOk, headed, headerOk, executed, executionOk, revealed, randaoOk,
      eth1Ok⟩
  -- The state after those steps is the state at which the operations start.
  have started : OperationsInput config .bls engine state carrying input :=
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
  have eth1Same : ∀ early : fork < .heze, input.eth1Data early = state.eth1Data early := by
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
    frame.genesisValidatorsRoot, ?_, ?_, sync, ?_, ?_⟩, indexI, eth1Same, pendingI, scoresI,
    (congrArg BeaconState.earliestExitEpoch rest).trans earliestE⟩
  -- The committees read the registry and mixes that the RANDAO step does not write.
  · intro epoch low high
    have previous := getPreviousEpoch_toNat state
    have lowNat := UInt64.le_iff_toNat_le.mp low
    exact CommitteesKept.of_activeKept apart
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
theorem stateBeforeOperations_honestBlock
    -- The encoding of a block body is lawful.
    [LawfulSszType (BeaconBlockBody preset fork)]
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {state : BeaconState preset fork} {key : Signatures.SecretKey}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    -- An honest proposer may build the block, which from Gloas carries no parent payload request.
    (honest : HonestBlock config state key block)
    -- The proposer holds the public key of the secret key, and is not slashed.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.pubkey = Signatures.skToPk key ∧ validator.slashed = false)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Before Heze, the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .heze, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The number of slots of a voting period fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- From Gloas, the body is sized.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas, the execution part passes after the header, with the execution layer's payload.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config .bls engine headed block.body bellatrix = .ok executed)
    -- From Gloas, the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config .bls state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) :
    -- The steps before the operations pass, with a state `input`.
    ∃ input, stateBeforeOperations config .bls engine state block = .ok input ∧
      -- The state `input` names the proposer of the block.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- From Altair, `input` agrees with the state on what the attestations read.
      AttestationReadsKept state input := by
  obtain ⟨input, computed, proposer, kept, -⟩ := stateBeforeOperations_honestBlock_deposits
    apart honest rfl owned fresh votesRoom periodFits sized executes withdraws
  exact ⟨input, computed, proposer, kept⟩

end EthLib.Consensus
