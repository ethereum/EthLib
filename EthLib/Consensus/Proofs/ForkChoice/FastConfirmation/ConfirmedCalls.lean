module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginDrift
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Committees
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedWalk
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.ProposerHead
import EthLib.Consensus.Proofs.ForkChoice.RealizedJustification
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# The walk of a confirming call and its invariant

One honest validator calls the rule at consecutive slots.

Each call stores a confirmed root, the start it selected or a root of the walk from its head.

The call invariant of a stored root says that up-to-date honest heads descend from it.

Given the invariant and the coverage of the start, each walked member is covered to the horizon.

Otherwise two honest stores collide, or accountable-safety evidence holds.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz SszType

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {optimistic : ℕ → OptimisticStore preset fork}

/-! ## The calls of one validator and their obligations

Each call assumes inputs that the rule does not check, for the call and for each walked member.
-/

/-- One call of the rule in a run of calls by one validator. -/
def CallAt (u : ValidatorIndex) (optimistic : ℕ → OptimisticStore preset fork) (events : List ℕ)
    (first : FastConfirmationStore) (i n : ℕ) (fcr after : FastConfirmationStore) : Prop :=
  events[i]? = some n ∧
    ((events.take i).map fun k => ((e.world k).state u, optimistic k)).foldlM
      (fun fcr call => call.1.onFastConfirmation config call.2 fcr) first = .ok fcr ∧
    ((e.world n).state u).onFastConfirmation config (optimistic n) fcr = .ok after

/-- The inputs of the coverage step for one walked member of one call. -/
def MemberObligations [DecidablePred (· ∈ J)] (u : ValidatorIndex) (n : ℕ) (head : Root)
    (source : BeaconState preset fork) (slot : Slot) (member : Root) (limit : ℕ) : Prop :=
  -- They read the member's block, its parent, the proposer score and the windows of the parent.
  ∀ (block parent : BeaconBlock preset fork) (first last beforeBlock : Slot)
    (boost maximum support discount adversary : Gwei)
    (parentParticipants : Std.TreeSet ValidatorIndex),
    ((e.world n).state u).block member = .ok block →
    ((e.world n).state u).block block.parentRoot = .ok parent →
    computeProposerScore config source = .ok boost →
    addChecked parent.slot 1 = .ok first → subChecked slot 1 = .ok last →
    subChecked block.slot 1 = .ok beforeBlock →
    ((e.world n).state u).computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum →
    ((e.world n).state u).getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants →
    ((e.world n).state u).scoreFromTally (((e.world n).state u).tallyVotes source)
      { root := member } = .ok support →
    ((e.world n).state u).computeEmptySlotSupportDiscount config head source member =
      .ok discount →
    ((e.world n).state u).getAdversarialWeight config head source member = .ok adversary →
    -- The member's margin then exceeds the committee weight, the boost and the adversary's weight.
    --
    -- With a positive `shift`, the margin asks more than the rule's one-confirmation test.
    ∃ shift, maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
        discount.toNat + 2 * support.toNat ∧
      -- The excess `shift` pays for the drift of each later window from the source's balances.
      --
      -- An assumption on the runs from the source: the excess covers their drift over four epochs.
      --
      -- A near receiver's justified state is such a run's last state, unless two stores collide.
      RunDriftReserve (config := config) (checks := checks) (J := J) source shift ∧
      -- Each later window keeps the near exit reserve of the source.
      --
      -- The reserve of each later window is an assumption on the run too.
      (∀ x ∈ J, ∀ m (referenceSlot finish : Slot), limit ≤ (e.world m).time →
        UpToDate config checks sources (e.world m).time ((e.world m).view x)
          ((e.world m).state x) →
        ((e.world m).state x).getCurrentSlot config = .ok referenceSlot →
        subChecked referenceSlot 1 = .ok finish →
        SourceWindowReserveWith (J := J) (config := config) ((e.world n).state u) head source
          first finish (exitReserveNear source)) ∧
      -- The late duty majority of the parent's epoch holds from the call to the horizon.
      --
      -- An assumption on the run: the late duty majority and the newly active voters of the window.
      --
      -- The majority buys the receivers more than two epochs after the parent's epoch.
      --
      -- It needs one epoch's honest duties to outweigh the rest of the active stake and the boost.
      LateDutyMajority (e := e) (computeEpochAtSlot preset parent.slot) (e.world n).time limit ∧
      -- The newly active voters of the parent's window also hold from the call to the horizon.
      --
      -- They buy the voters activated two epochs after the parent.
      NewlyActiveVotersInHeadWindow (e := e) block.parentRoot (e.world n).time limit

/-- The inputs of one confirming call that the call step assumes.

They apply only when the call walks from its head to the start it selected, through the stored root.

An assumption on the run: the count bounds, the realized guards and each member's obligations.

The rule checks none of them.

They buy the call's honest target count and the realized justification of each walked root.

A call that keeps its start walks no roots, so it assumes nothing. -/
def CallObligations [DecidablePred (· ∈ J)] (margin limit : ℕ) (u : ValidatorIndex)
    (optimistic : ℕ → OptimisticStore preset fork) (n : ℕ) (fcr after : FastConfirmationStore) :
    Prop :=
  ∀ (head : ForkChoiceNode) (slot : Slot) (start : Root) (source : BeaconState preset fork)
    (chain later : List Root),
    ((e.world n).state u).getHead config = .ok head →
    ((e.world n).state u).getCurrentSlot config = .ok slot →
    ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot head.root slot
      start →
    ((e.world n).state u).checkpointState after.currentEpochObservedJustifiedCheckpoint =
      .ok source →
    ((e.world n).state u).getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later) →
    -- They are the count bounds, which carry the call's pin reserve on top of the margin.
    (∀ slot (pulled anc fin : BeaconState preset fork) (target : Checkpoint),
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      isStartSlotAtEpoch preset slot = .ok false →
      ((e.world n).state u).getPulledUpHeadState config head.root = .ok pulled →
      ((e.world n).state u).getCurrentTarget config head.root = .ok target →
      ((e.world n).state u).blockStates[target.root]? = some anc →
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      TargetCountBounds (e := e) (margin + pinReserve config pulled anc fin) u n head.root) ∧
    -- They include the realized justification guards of the accepted roots.
    AcceptedRealizedRecent ((e.world n).state u) (chain ++ [after.confirmedRoot]) ∧
    AcceptedRealizedHead ((e.world n).state u) config head.root (chain ++ [after.confirmedRoot]) ∧
    -- They include each member's inputs.
    ∀ member ∈ chain ++ [after.confirmedRoot],
      MemberObligations (e := e) u n head.root source slot member limit

/-- An assumption on a segment: up to the limit, each member's parent has the early read.

The read is of the justified checkpoints between the source's epoch and the target's.

A walk of the rule proves it under the call-step premises, unless a collision or evidence holds. -/
def EarlyEpochReads (u : ValidatorIndex) (n : ℕ) (head : Root) (members : List Root)
    (checkpoint : Checkpoint) (limit : ℕ) : Prop :=
  -- Take a member, its block, its parent's block and the call's current target.
  ∀ member ∈ members, ∀ (block parent : BeaconBlock preset fork) (target : Checkpoint),
    ((e.world n).state u).block member = .ok block →
    ((e.world n).state u).block block.parentRoot = .ok parent →
    ((e.world n).state u).getCurrentTarget config head = .ok target →
    -- Receivers justified strictly between the source's epoch and the target's read the source.
    --
    -- Or two honest stores collide by the limit.
    EarlyJustifiedReadsSource (e := e) block.parentRoot parent n limit checkpoint target

/-- An assumption on a segment: up to the limit, each member's parent has the call-epoch read.

At each time from the call, the read may use that every member covers honest heads until then. -/
def CallEpochReads (u : ValidatorIndex) (n : ℕ) (head : Root) (members : List Root)
    (checkpoint : Checkpoint) (limit : ℕ) : Prop :=
  ∀ T, (e.world n).time ≤ T → T ≤ limit →
    -- Every member covers honest heads from the call to before time `T`.
    (∀ member ∈ members, HonestHeadsCover (e := e) member (e.world n).time T) →
    -- Take a member, its block, its parent's block and the call's current target.
    ∀ member ∈ members, ∀ (block parent : BeaconBlock preset fork) (target : Checkpoint),
      ((e.world n).state u).block member = .ok block →
      ((e.world n).state u).block block.parentRoot = .ok parent →
      ((e.world n).state u).getCurrentTarget config head = .ok target →
      -- Receivers by `T` justified at the target's epoch but not at the target read the source.
      CallEpochJustifiedReadsSource (e := e) block.parentRoot parent n T limit checkpoint target

/-! ## The confirmation of an honest store -/

variable (e) [DecidablePred (· ∈ J)] in
/-- Lemmas 4 and 3 of the paper for a block that the store of an honest validator confirms. -/
theorem Execution.lt_two_mul_honest_supportersOf_of_isOneConfirmed
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- No honest store lists an honest equivocator at the start.
    (start : ∀ u ∈ J, ∀ v ∈ (e.start u).equivocatingIndices, v ∉ J)
    -- An event and a validator.
    (n : ℕ) {u : ValidatorIndex}
    -- The validator is honest, so no equivocator its store knows is honest.
    (receiver : u ∈ J)
    -- The head, the block, the source of balances, the slots, the committees and the weights.
    {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {participants : Std.TreeSet ValidatorIndex}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- Each position of the registry of the source of balances fits a 64-bit index.
    (indexable : balanceSource.RegistryIndexable)
    -- The store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok currentSlot)
    -- The store holds the block.
    (blockOk : ((e.world n).state u).block root = .ok block)
    -- The store holds the parent of the block.
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parentBlock)
    -- The proposer score is read from the source of balances.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The first slot is the one after the parent's slot.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The last slot is the one before the current slot.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The maximum support is the weight of the committees from the first to the last slot.
    (maximumOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots head balanceSource
      firstSlot lastSlot = .ok maximumSupport)
    -- The discount is the votes for the parent from the empty slots, less their adversarial weight.
    (discountOk : ((e.world n).state u).computeEmptySlotSupportDiscount config head balanceSource
      root = .ok discount)
    -- The adversary is the largest weight that the adversary can give the block.
    (adversaryOk : ((e.world n).state u).getAdversarialWeight config head balanceSource root =
      .ok adversary)
    -- The range from the start slot to the last slot has that same adversarial weight.
    (rangeOk : ((e.world n).state u).computeAdversarialWeight config head balanceSource startSlot
      lastSlot = .ok adversary)
    -- The participants are the members of the committees of that range.
    (participantsOk : ((e.world n).state u).getCommitteesBetweenSlots head startSlot lastSlot =
      .ok participants)
    -- The store finds the block one-confirmed.
    (confirmed : ((e.world n).state u).isOneConfirmed config (optimistic n) head balanceSource
      (((e.world n).state u).tallyVotes balanceSource) root = .ok true)
    -- Each supporter of the block is a participant.
    (supportersIn : ∀ v ∈ ((e.world n).state u).supportersOf balanceSource { root },
      v ∈ participants)
    -- Each effective balance of the source is a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- An increment is a whole number of 100 Gwei.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The Byzantine validators hold at most the threshold share of the active participants' stake.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
      (Store.activeMembers balanceSource participants) J
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- Maximum support plus proposer score is below the discount plus twice the honest support.
    maximumSupport.toNat + proposerScore.toNat <
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        {v ∈ ((e.world n).state u).supportersOf balanceSource { root } | v ∈ J} :=
  Store.lt_two_mul_honest_supportersOf_of_isOneConfirmed indexable slotOk blockOk parentOk boostOk
    firstOk lastOk maximumOk discountOk adversaryOk rangeOk participantsOk confirmed supportersIn
    -- The store-level form of Lemmas 4 and 3 assumes that no known equivocator is honest.
    --
    -- An honest execution discharges that assumption.
    aligned increment (e.equivocatingIndices_honest slots start n receiver) byzantine

namespace ConfirmedCalls

/-! ## The balance source of a walked member

The balance source of a call is on the chain of the parent of each walked member.
-/

/-- A passed chain-safety test reads the observed checkpoint on the confirmed root. -/
private theorem chainSafe_read {store : Store preset fork}
    {optimistic : OptimisticStore preset fork}
    {fcr : FastConfirmationStore} {head root : Root}
    (safe : store.isConfirmedChainSafe config optimistic fcr head root = .ok true) :
    store.getCheckpointBlock root fcr.currentEpochObservedJustifiedCheckpoint.epoch =
      .ok fcr.currentEpochObservedJustifiedCheckpoint.root := by
  unfold Store.isConfirmedChainSafe at safe
  rw [bind_ok_iff] at safe
  obtain ⟨checkpoint, checkpointOk, rest⟩ := safe
  split at rest
  · simp [pure, Except.pure] at rest
  · rename_i same
    simp only [ne_eq, Decidable.not_not] at same
    obtain ⟨block, blockOk, rfl⟩ := Store.getCheckpointForBlock_eq_ok_iff.mp checkpointOk
    rw [same]
    exact blockOk

/-- A block epoch read names a held block. -/
theorem found_of_blockEpoch {store : Store preset fork} {root : Root} {epoch : Epoch}
    (read : store.getBlockEpoch root = .ok epoch) :
    ∃ block : BeaconBlock preset fork, store.blocks[root]? = some block ∧
      computeEpochAtSlot preset block.slot = epoch := by
  unfold Store.getBlockEpoch at read
  obtain ⟨block, found, eq⟩ := bind_ok_iff.mp read
  simp only [pure, Except.pure, Except.ok.injEq] at eq
  exact ⟨block, Store.block_ok_iff.mp found, eq⟩

/-- A held block has an epoch. -/
private theorem blockEpoch_of_found {store : Store preset fork} {root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    ∃ epoch, store.getBlockEpoch root = .ok epoch :=
  ⟨computeEpochAtSlot preset block.slot, by
    simp [Store.getBlockEpoch, Store.block_ok_iff.mpr found, bind, Except.bind, pure,
      Except.pure]⟩

/-- When a root of the current epoch is one-confirmed, the current slot does not start the epoch. -/
private theorem not_start_of_confirmed
    -- A store and an optimistic store.
    {store : Store preset fork} {optimistic : OptimisticStore preset fork}
    -- The handlers build the store from the anchor block and state, with a forward clock.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store reads its current slot.
    {slot : Slot} (slotOk : store.getCurrentSlot config = .ok slot)
    -- A root, a head and a source of balances.
    {root head : Root} {source : BeaconState preset fork}
    -- The root's block is in the epoch of the current slot.
    (rootEpochOk : store.getBlockEpoch root = .ok (computeEpochAtSlot preset slot))
    -- The root is one-confirmed.
    (confirmed : store.isOneConfirmed config optimistic head source (store.tallyVotes source) root =
      .ok true) :
    -- The current slot is not the first slot of an epoch.
    isStartSlotAtEpoch preset slot = .ok false := by
  -- At that slot the root would be a block at the current slot, which is never one-confirmed.
  obtain ⟨block, held, epochEq⟩ := found_of_blockEpoch rootEpochOk
  obtain ⟨current, currentOk, blocksLe, -⟩ := forward.slots_le_current slots anchorSlot
  obtain rfl : current = slot := Except.ok.inj (currentOk.symm.trans slotOk)
  rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not]
  intro zero
  apply Store.not_isOneConfirmed_of_slot_eq_current forward currentOk held ?_ confirmed
  apply UInt64.toNat_inj.mp
  have le := UInt64.le_iff_toNat_le.mp (blocksLe root block held)
  have epochNat := congrArg UInt64.toNat epochEq
  simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
  have slotDiv := Nat.mod_add_div current.toNat preset.SLOTS_PER_EPOCH.toNat
  have blockDiv := Nat.mod_add_div block.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [← epochNat] at slotDiv
  omega

/-- The recency facts of a root for a call of epoch `E` with observed checkpoint `c`.

They apply when the root's epoch is at least `E - 1`.

The root's epoch is then at most one past the store's unrealized justified epoch.

The checkpoint is at most two epochs before `E`, and the root reads it on its chain. -/
private def Recent (store : Store preset fork) (E : ℕ) (c : Checkpoint) (r : Root) : Prop :=
  ∀ be : Epoch, store.getBlockEpoch r = .ok be → E ≤ be.toNat + 1 →
    be.toNat ≤ store.unrealizedJustifiedCheckpoint.epoch.toNat + 1 ∧
    E ≤ c.epoch.toNat + 2 ∧ store.getCheckpointBlock r c.epoch = .ok c.root

/-- A checked walk's start is in epoch `E - 1` or later, so its recency facts apply. -/
private theorem checked_start
    -- A store, an epoch `E`, a checkpoint `c` and a slot.
    {store : Store preset fork} {E : ℕ} {c : Checkpoint} {slot : Slot}
    -- The store reads the slot as its current slot.
    (slotOk : store.getCurrentSlot config = .ok slot)
    -- `E` is the epoch of that slot.
    (hE : (computeEpochAtSlot preset slot).toNat = E)
    -- The rule's store, the head, the start and the confirmed root.
    {fcr : FastConfirmationStore} {head start root : Root}
    -- The start has the recency facts for `E` and `c`.
    (startRec : Recent store E c start)
    -- The root passes the checkpoint tests of the walk from the start.
    (checked : store.FastConfirmationChecked config fcr head start root) :
    -- The store holds the start's block.
    ∃ startBlock : BeaconBlock preset fork, store.blocks[start]? = some startBlock ∧
      -- That block is in epoch `E - 1` or later.
      E ≤ (computeEpochAtSlot preset startBlock.slot).toNat + 1 ∧
      -- The epoch of `c` is at most two epochs before `E`.
      E ≤ c.epoch.toNat + 2 ∧
      -- The checkpoint block of the start at the epoch of `c` is the root of `c`.
      store.getCheckpointBlock start c.epoch = .ok c.root := by
  obtain ⟨epoch, slot', rootEpoch, startEpoch, epochOk, slotOk', -, startOk, recent, -⟩ :=
    checked
  obtain rfl : slot' = slot := Except.ok.inj (slotOk'.symm.trans slotOk)
  obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
  obtain ⟨startBlock, startFound, rfl⟩ := found_of_blockEpoch startOk
  obtain ⟨-, R, T⟩ := startRec _ startOk (by omega)
  exact ⟨startBlock, startFound, by omega, R, T⟩

/-- Each walked member's parent is the start or a root of the walk, so it is above the start. -/
private theorem parent_above {store : Store preset fork} {head start member : Root}
    {members later : List Root} {startBlock block : BeaconBlock preset fork}
    (startFound : store.blocks[start]? = some startBlock)
    (walked : store.getAncestorRoots head start = .ok (members ++ later))
    (mem : member ∈ members) (blockOk : store.block member = .ok block) :
    store.isAncestor { root := block.parentRoot } { root := start } = .ok true := by
  obtain ⟨older, newer, split⟩ := List.append_of_mem (List.mem_append_left later mem)
  rw [split] at walked
  rw [(Store.parentRoot_of_getAncestorRoots walked blockOk).1]
  cases last : older.getLast? with
  | none => exact Store.isAncestor_self (node := ⟨start, .pending⟩) startFound
  | some x =>
    exact Store.isAncestor_terminal_of_getAncestorRoots walked
      (List.mem_append_left _ (List.mem_of_getLast? last))

/-- The source of a call is on the chain of each walked member's parent. -/
private theorem parent_source
    -- A store.
    {store : Store preset fork}
    -- The handlers build the store from the anchor block and state, with a forward clock.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch `E`, a checkpoint `c`, and the store's current slot.
    {E : ℕ} {c : Checkpoint} {slot : Slot} (slotOk : store.getCurrentSlot config = .ok slot)
    -- `E` is the epoch of that slot.
    (hE : (computeEpochAtSlot preset slot).toNat = E)
    -- The epoch of `c` is before `E`.
    (below : c.epoch.toNat + 1 ≤ E)
    -- The rule's store, the head, the start, the confirmed root, and the walk's roots.
    {fcr : FastConfirmationStore} {head start root : Root} {chain later : List Root}
    -- The start has the recency facts for `E` and `c`.
    (startRec : Recent store E c start)
    -- The root passes the checkpoint tests of the walk from the start.
    (checked : store.FastConfirmationChecked config fcr head start root)
    -- The walk from the start to the head passes `chain`, then the root.
    (walked : store.getAncestorRoots head start = .ok (chain ++ root :: later))
    -- A member of `chain` or the root itself.
    {member : Root} (mem : member ∈ chain ++ [root])
    -- The member's block and its parent's block.
    {block parent : BeaconBlock preset fork}
    -- The store holds the member's block.
    (blockOk : store.block member = .ok block)
    -- The store holds its parent's block.
    (parentOk : store.block block.parentRoot = .ok parent) :
    -- The checkpoint `c` is on the parent's chain, in the parent's epoch or one of the two before.
    SourceOnParentChain store c block.parentRoot parent := by
  obtain ⟨startBlock, startFound, recent, R, T⟩ := checked_start slotOk hE startRec checked
  have descends := parent_above (members := chain ++ [root]) startFound (by simpa using walked)
    mem blockOk
  have parentFound := Store.block_ok_iff.mp parentOk
  obtain ⟨found, foundAt, le⟩ := Store.slot_le_of_isAncestor startFound descends
  obtain rfl : found = parent := Option.some.inj (foundAt.symm.trans parentFound)
  have above := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp le)
  have current := forward.block_epoch_le_current slots anchorSlot slotOk parentFound
  refine ⟨by omega, by omega, ?_⟩
  exact Store.getCheckpointBlock_of_ancestor_epoch startFound descends (by omega) T

/-- A checked walk's confirmed root keeps the recency facts of its start. -/
private theorem root_recent
    -- A store and an optimistic store.
    {store : Store preset fork} {optimistic : OptimisticStore preset fork}
    -- The handlers build the store from the anchor block and state, with a forward clock.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch `E`, a checkpoint `c`, and the store's current slot.
    {E : ℕ} {c : Checkpoint} {slot : Slot} (slotOk : store.getCurrentSlot config = .ok slot)
    -- `E` is the epoch of that slot.
    (hE : (computeEpochAtSlot preset slot).toNat = E)
    -- The epoch of `c` is before `E`.
    (below : c.epoch.toNat + 1 ≤ E)
    -- The rule's store, the head, the start, the confirmed root, and the walk's roots.
    {fcr : FastConfirmationStore} {head start root : Root} {chain later : List Root}
    -- A source of balances.
    {source : BeaconState preset fork}
    -- The start has the recency facts for `E` and `c`.
    (startRec : Recent store E c start)
    -- The root passes the checkpoint tests of the walk from the start.
    (checked : store.FastConfirmationChecked config fcr head start root)
    -- The walk from the start to the head passes `chain`, then the root.
    (walked : store.getAncestorRoots head start = .ok (chain ++ root :: later))
    -- The root is one-confirmed.
    (confirmed : store.isOneConfirmed config optimistic head source (store.tallyVotes source) root =
      .ok true) :
    -- The root has the recency facts for `E` and `c`.
    Recent store E c root := by
  obtain ⟨startBlock, startFound, recent, R, T⟩ := checked_start slotOk hE startRec checked
  intro be beOk _
  obtain ⟨epoch, slot', rootEpoch, startEpoch, epochOk, slotOk', rootOk, -, -, branches⟩ :=
    checked
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
  obtain rfl : be = rootEpoch := Except.ok.inj (beOk.symm.trans rootOk)
  have descends := Store.isAncestor_terminal_of_getAncestorRoots (member := root) walked (by simp)
  refine ⟨?_, R, Store.getCheckpointBlock_of_ancestor_epoch startFound descends
    (by omega) T⟩
  -- A current-epoch root is not at its epoch's first slot, so the call kept a realized check.
  by_cases same : be = computeEpochAtSlot preset slot
  · have inside := not_start_of_confirmed forward slots anchorSlot slotOk (same ▸ rootOk)
      confirmed
    rcases branches with ⟨-, different, -⟩ | ⟨nonStart, -, -⟩
    · exact absurd same different
    -- That check reads the root's unrealized justification, which the store's own epoch bounds.
    · obtain ⟨j, jOk, jLe⟩ := nonStart inside
      have := UInt64.le_iff_toNat_le.mp (forward.unrealizedJustification_epoch_le sound positive
        slots (Store.unrealizedJustification_found jOk))
      rw [same]
      omega
  -- An older root reads a voting source at most two epochs back, which the store also bounds.
  · obtain ⟨rootBlock, rootFound, rfl⟩ := found_of_blockEpoch rootOk
    have current := forward.block_epoch_le_current slots anchorSlot slotOk rootFound
    have voting : ∃ voteSource : Checkpoint, ∃ r,
        store.getVotingSource config r = .ok voteSource ∧
        (computeEpochAtSlot preset slot).toNat ≤ voteSource.epoch.toNat + 2 := by
      rcases branches with ⟨-, -, ⟨voteSource, voteOk, voteLe, -⟩, -⟩ | ⟨-, -, older⟩
      · exact ⟨voteSource, _, voteOk, voteLe⟩
      · obtain ⟨voteSource, voteOk, voteLe⟩ := (older same).1
        exact ⟨voteSource, _, voteOk, voteLe⟩
    obtain ⟨voteSource, r, voteOk, voteLe⟩ := voting
    have := UInt64.le_iff_toNat_le.mp (forward.votingSource_epoch_le sound positive slots voteOk)
    have := UInt64.toNat_inj.not.mpr same
    omega

/-- A successful call returns a held block. -/
theorem root_known
    -- A store and an optimistic store.
    {store : Store preset fork} {optimistic : OptimisticStore preset fork}
    -- The handlers build the store from the anchor block and state.
    (reached : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block sits at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The ring of block roots covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The root of the anchor state is not the zero root.
    (nonzero : hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- The rule's store before and after the call.
    {fcr after : FastConfirmationStore}
    -- The call succeeds.
    (called : store.onFastConfirmation config optimistic fcr = .ok after) :
    -- The store holds the returned root's block, so it has an epoch.
    ∃ epoch, store.getBlockEpoch after.confirmedRoot = .ok epoch := by
  obtain ⟨head, slot, start, -, -, selected, result⟩ := Store.onFastConfirmation_checked called
  rcases result with same | ⟨-, checked, -⟩
  · rw [same]
    obtain ⟨base, baseCase, startCase⟩ := selected
    rcases startCase with ⟨rfl, _⟩ | ⟨rfl, _, ⟨block, _, found, _⟩, _⟩
    · rcases baseCase with ⟨rfl, ⟨_, blockEpoch, _, known, _⟩, _⟩ | ⟨rfl, _⟩
      · exact ⟨blockEpoch, known⟩
      · obtain ⟨block, found⟩ := reached.finalized_known sound (UInt64.le_of_eq anchorSlot)
          positive window fun zero => nonzero (by rw [reached.anchorState_root, zero])
        exact blockEpoch_of_found found
    · exact blockEpoch_of_found (Store.block_ok_iff.mp found)
  · obtain ⟨_, _, rootEpoch, _, _, _, known, _⟩ := checked
    exact ⟨rootEpoch, known⟩

/-- A call after the first one has the call before it, whose result the call reads. -/
theorem callAt_previous {u : ValidatorIndex} {events : List ℕ}
    {first : FastConfirmationStore} {j n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events first (j + 1) n fcr after) :
    ∃ m fcr', CallAt (e := e) u optimistic events first j m fcr' fcr := by
  obtain ⟨found, run, called⟩ := calls
  have lt : j < events.length := by
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
    omega
  refine ⟨events[j], ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some, List.map_append,
    List.foldlM_append] at run
  obtain ⟨fcr', before, step⟩ := bind_ok_iff.mp run
  simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_ok_iff] at step
  obtain ⟨last, lastOk, eq⟩ := step
  simp only [pure, Except.pure, Except.ok.injEq] at eq
  subst eq
  exact ⟨fcr', List.getElem?_eq_getElem lt, before, lastOk⟩

/-- After a successful call, the slot after the slot of its store fits in 64 bits. -/
theorem exists_next_slot_of_onFastConfirmation {store : Store preset fork}
    {optimistic : OptimisticStore preset fork} {fcr after : FastConfirmationStore} {slot : Slot}
    -- The call succeeds.
    (called : store.onFastConfirmation config optimistic fcr = .ok after)
    -- The clock of its store is in the slot `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot) :
    -- The slot after `slot` fits in 64 bits.
    ∃ next, addChecked slot 1 = .ok next := by
  unfold Store.onFastConfirmation at called
  simp only [bind_ok_iff] at called
  obtain ⟨head, -, updated, update, -⟩ := called
  unfold Store.updateFastConfirmationVariables at update
  simp only [bind_ok_iff] at update
  obtain ⟨slot', slotOk', next, nextOk, -⟩ := update
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  exact ⟨next, mapError_ok_iff.mp nextOk⟩

/-- At an epoch's first slot, a call observes the unrealized checkpoint of the call before. -/
theorem observed_eq_unrealized_of_epoch_start
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    {storeBefore store : Store preset fork}
    {optimisticBefore optimistic : OptimisticStore preset fork}
    {fcr between after : FastConfirmationStore} {slotBefore slot : Slot}
    -- The call before succeeds and returns `between`.
    (calledBefore : storeBefore.onFastConfirmation config optimisticBefore fcr = .ok between)
    -- The clock of the store of the call before is in the slot `slotBefore`.
    (slotBeforeOk : storeBefore.getCurrentSlot config = .ok slotBefore)
    -- The call reads `between` and succeeds.
    (called : store.onFastConfirmation config optimistic between = .ok after)
    -- The clock of the store of the call is in the slot `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot)
    -- The slot `slot` is the slot after `slotBefore`.
    (step : addChecked slotBefore 1 = .ok slot)
    -- The slot `slot` is the first slot of an epoch.
    (atStart : isStartSlotAtEpoch preset slot = .ok true) :
    -- The call observes the unrealized justified checkpoint of the store of the call before.
    after.currentEpochObservedJustifiedCheckpoint =
      storeBefore.unrealizedJustifiedCheckpoint := by
  obtain ⟨current, currentOk, -, keepGreatest, startCase, -⟩ :=
    Store.onFastConfirmation_checkpoints called
  obtain rfl : slot = current := Except.ok.inj (slotOk.symm.trans currentOk)
  obtain ⟨previous, previousOk, toGreatest, -, -, -⟩ :=
    Store.onFastConfirmation_checkpoints calledBefore
  obtain rfl : slotBefore = previous := Except.ok.inj (slotBeforeOk.symm.trans previousOk)
  obtain ⟨next, nextOk⟩ := exists_next_slot_of_onFastConfirmation called slotOk
  rw [(startCase atStart).1,
    keepGreatest next nextOk (isStartSlotAtEpoch_next_eq_false long nextOk atStart),
    toGreatest slot step atStart]

/-- The premises of the run of calls, bundled once. -/
structure CallsCtx (anchor : Store preset fork) (u : ValidatorIndex) (events : List ℕ)
    (firstSlot : Slot) (limit : ℕ) : Prop extends AnchorCtx (e := e) anchor where
  sound : Invariant anchorState
  slots : 0 < config.SLOT_DURATION_MS
  positive : 0 < preset.SLOTS_PER_EPOCH.toNat
  long : 1 < preset.SLOTS_PER_EPOCH
  window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  roots : HeldBlockStateRootsNonzero (e := e) limit
  absent : AnchorParentAbsent (e := e) limit
  caller : u ∈ J
  anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot
  atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
    ((e.world n).state u).getCurrentSlot config = .ok slot ∧
    slot.toNat = firstSlot.toNat + i ∧
    computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
    (e.world n).time = begin.toNat

section Calls

variable {anchor : Store preset fork} {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
  {limit : ℕ}

/-- The caller's stores are forward reachable. -/
theorem CallsCtx.forward (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    (n : ℕ) : Store.ForwardReachable config anchorState anchorBlock ((e.world n).state u) :=
  e.forwardReachable
    (fun x hx => (ctx.start x hx).symm ▸ Store.ForwardReachable.anchor ctx.anchored) n u
    ctx.caller

/-- A call's slot and time. -/
private theorem call_slot (ctx : CallsCtx (e := e) anchor u events firstSlot limit) {i n : ℕ}
    (found : events[i]? = some n) :
    ∃ slot, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      (e.world n).time =
        genesisTimeMs.toNat + (firstSlot.toNat + i) * config.SLOT_DURATION_MS.toNat := by
  obtain ⟨slot, begin, slotOk, slotNat, beginOk, timeEq⟩ := ctx.atSlots i n found
  obtain ⟨start, startOk, value, -⟩ := exists_timeAtSlotMs_of_le (UInt64.le_refl slot) beginOk
  rw [beginOk, Except.ok.injEq] at startOk
  subst startOk
  exact ⟨slot, slotOk, slotNat, by rw [timeEq, value, slotNat]⟩

/-- Earlier calls are at earlier events and times. -/
theorem call_order (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    {j i m n : ℕ} (fm : events[j]? = some m) (fn : events[i]? = some n) (lt : j < i) :
    m < n ∧ (e.world m).time < (e.world n).time := by
  obtain ⟨-, -, -, tm⟩ := call_slot ctx fm
  obtain ⟨-, -, -, tn⟩ := call_slot ctx fn
  have D := UInt64.lt_iff_toNat_lt.mp ctx.slots
  simp only [UInt64.toNat_zero] at D
  have : (firstSlot.toNat + j) * config.SLOT_DURATION_MS.toNat <
      (firstSlot.toNat + i) * config.SLOT_DURATION_MS.toNat :=
    Nat.mul_lt_mul_of_pos_right (by omega) D
  have timeLt : (e.world m).time < (e.world n).time := by omega
  refine ⟨?_, timeLt⟩
  by_contra h
  have back := e.monotone_time (Nat.le_of_not_gt h)
  dsimp only at back
  omega

/-- The first call reads the anchor's fast confirmation store.

Its observed checkpoint is the anchor's finalized one. -/
theorem call_zero (long : 1 < preset.SLOTS_PER_EPOCH) {n : ℕ}
    {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) 0 n fcr after) :
    fcr = getFastConfirmationStore anchor ∧
      after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint := by
  obtain ⟨-, run, called⟩ := calls
  simp only [List.take_zero, List.map_nil, List.foldlM_nil, pure, Except.pure,
    Except.ok.injEq] at run
  subst run
  refine ⟨rfl, ?_⟩
  obtain ⟨slot, slotOk, -, keepPrev, atStart, notStart⟩ :=
    Store.onFastConfirmation_checkpoints called
  by_cases zero : slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0
  · have st : isStartSlotAtEpoch preset slot = .ok true := by
      rw [isStartSlotAtEpoch_eq]
      simp [zero]
    obtain ⟨next, nextOk⟩ := exists_next_slot_of_onFastConfirmation called slotOk
    rw [(atStart st).1, keepPrev next nextOk (isStartSlotAtEpoch_next_eq_false long nextOk st)]
    rfl
  · have st : isStartSlotAtEpoch preset slot = .ok false := by
      rw [isStartSlotAtEpoch_eq]
      simp [zero]
    rw [(notStart st).1]
    rfl

/-- A later call reads the call before it. -/
theorem call_succ
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- A call number, an event, and the rule's store before and after the call.
    {j n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `j + 1` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) (j + 1) n
      fcr after) :
    -- Call `j` is at an event `m` and returns the store that call `j + 1` reads.
    ∃ m fcr', CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m fcr' fcr ∧
      -- Event `m` is before event `n`.
      m < n ∧
      -- Its time is earlier.
      (e.world m).time < (e.world n).time ∧
      -- The caller's store at event `n` reads its current slot.
      ∃ slot, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
        -- That slot is `j + 1` slots after the first slot.
        slot.toNat = firstSlot.toNat + (j + 1) ∧
        -- At an epoch's first slot, it observes the unrealized justified checkpoint of store `m`.
        ((isStartSlotAtEpoch preset slot = .ok true ∧
            after.currentEpochObservedJustifiedCheckpoint =
              ((e.world m).state u).unrealizedJustifiedCheckpoint) ∨
          -- At any other slot, the call keeps the observed checkpoint of the call before.
          (isStartSlotAtEpoch preset slot = .ok false ∧
            after.currentEpochObservedJustifiedCheckpoint =
              fcr.currentEpochObservedJustifiedCheckpoint)) := by
  obtain ⟨m, fcr', prev⟩ := callAt_previous calls
  obtain ⟨mn, tlt⟩ := call_order ctx prev.1 calls.1 (by omega)
  obtain ⟨slotN, slotNOk, slotNNat, -⟩ := call_slot ctx calls.1
  obtain ⟨slotM, slotMOk, slotMNat, -⟩ := call_slot ctx prev.1
  obtain ⟨sN, sNOk, -, -, -, notStart⟩ := Store.onFastConfirmation_checkpoints calls.2.2
  obtain rfl : slotN = sN := Except.ok.inj (slotNOk.symm.trans sNOk)
  refine ⟨m, fcr', prev, mn, tlt, slotN, slotNOk, slotNNat, ?_⟩
  by_cases zero : slotN.toNat % preset.SLOTS_PER_EPOCH.toNat = 0
  · have st : isStartSlotAtEpoch preset slotN = .ok true := by
      rw [isStartSlotAtEpoch_eq]
      simp [zero]
    have step : addChecked slotM 1 = .ok slotN := addChecked_ok_iff.mpr ⟨by
      have := slotN.toNat_lt
      simp only [UInt64.toNat_one]
      omega, by simp only [UInt64.toNat_one]; omega⟩
    exact .inl ⟨st, observed_eq_unrealized_of_epoch_start ctx.long prev.2.2 slotMOk calls.2.2
      slotNOk step st⟩
  · have st : isStartSlotAtEpoch preset slotN = .ok false := by
      rw [isStartSlotAtEpoch_eq]
      simp [zero]
    exact .inr ⟨st, (notStart st).1⟩

/-- A call observes the anchor's finalized checkpoint, or an earlier call's pending one. -/
theorem call_observed_origin
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after) :
    -- Either the observed checkpoint is the anchor's finalized checkpoint.
    after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint ∨
      -- Or an earlier call `j` at event `m` and two slots exist.
      ∃ (j m : ℕ) (fcr' after' : FastConfirmationStore) (earlier current : Slot),
        CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m fcr' after' ∧
          -- Call `j` comes before call `i`.
          j < i ∧
        -- The store at event `m` reads the earlier slot as its current slot.
        ((e.world m).state u).getCurrentSlot config = .ok earlier ∧
        -- The store at event `n` reads the current slot.
        ((e.world n).state u).getCurrentSlot config = .ok current ∧
        -- The earlier slot is before the current slot.
        earlier < current ∧
        -- Its epoch is before the current slot's epoch.
        computeEpochAtSlot preset earlier < computeEpochAtSlot preset current ∧
        -- The observed checkpoint is the unrealized justified one of the store at event `m`.
        after.currentEpochObservedJustifiedCheckpoint =
          ((e.world m).state u).unrealizedJustifiedCheckpoint := by
  induction i generalizing n fcr after with
  | zero => exact .inl (call_zero ctx.long calls).2
  | succ i ih =>
    obtain ⟨m, fcr', prev, -, -, slot, slotOk, slotNat, cases'⟩ := call_succ ctx calls
    obtain ⟨slotM, slotMOk, slotMNat, -⟩ := call_slot ctx prev.1
    have succ : (slotM.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
        slotM.toNat / preset.SLOTS_PER_EPOCH.toNat +
          if (slotM.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 then 1 else 0 := by
      rw [Nat.succ_div]
      simp [Nat.dvd_iff_mod_eq_zero]
    have slotEq : slot.toNat = slotM.toNat + 1 := by omega
    have epochNat (s : Slot) : (computeEpochAtSlot preset s).toNat =
        s.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
    rcases cases' with ⟨st, same⟩ | ⟨st, same⟩
    · -- At an epoch's first slot, the observed checkpoint is the previous call's pending one.
      rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq, slotEq] at st
      simp only [st, ↓reduceIte] at succ
      refine .inr ⟨i, m, fcr', fcr, slotM, slot, prev, by omega, slotMOk, slotOk,
        UInt64.lt_iff_toNat_lt.mpr (by omega), UInt64.lt_iff_toNat_lt.mpr ?_, same⟩
      rw [epochNat, epochNat, slotEq]
      omega
    · -- Elsewhere the call keeps the observed checkpoint of the previous call, of the same epoch.
      rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not, slotEq] at st
      simp only [st, ↓reduceIte, Nat.add_zero] at succ
      rcases ih prev with anchored | ⟨j, m', fcr'', after', earlier, current, call', lt,
          earlierOk, currentOk, slotLt, epochLt, eq⟩
      · exact .inl (same.trans anchored)
      obtain rfl : current = slotM := Except.ok.inj (currentOk.symm.trans slotMOk)
      refine .inr ⟨j, m', fcr'', after', earlier, slot, call', by omega, earlierOk, slotOk,
        UInt64.lt_iff_toNat_lt.mpr ?_, UInt64.lt_iff_toNat_lt.mpr ?_, same.trans eq⟩
      · have := UInt64.lt_iff_toNat_lt.mp slotLt
        omega
      · have := UInt64.lt_iff_toNat_lt.mp epochLt
        simp only [epochNat] at this ⊢
        rw [slotEq, succ]
        exact this

/-- An up-to-date honest receiver's justified epoch is at least a call's observed epoch. -/
theorem observed_epoch_le_justified
    -- The premises of the run of calls by the caller `u` hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- The network is synchronous with delay `Δ`.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- Up to the limit, validated delayed blocks pass the receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores agree on their blocks by the limit.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the run, at event `n`, turns the rule's store `fcr` into `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ}
    -- The receiver's event `k` is at or after the call.
    (afterCall : (e.world n).time ≤ (e.world k).time)
    -- The receiver's event is by the limit.
    (bounded : (e.world k).time ≤ limit)
    -- At event `k`, the receiver's store is up to date with its view.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- When the receiver's finalized epoch is before the observed one, the caller's store reads it.
    (reads : ((e.world k).state w).finalizedCheckpoint.epoch <
        -- At an epoch's first call, the observed checkpoint is the caller's justified checkpoint.
        after.currentEpochObservedJustifiedCheckpoint.epoch →
      -- The observed root's checkpoint block at that epoch is the receiver's finalized root.
      ((e.world n).state u).getCheckpointBlock after.currentEpochObservedJustifiedCheckpoint.root
        ((e.world k).state w).finalizedCheckpoint.epoch =
          .ok ((e.world k).state w).finalizedCheckpoint.root) :
    -- The observed epoch of the call is at most the receiver's justified epoch.
    after.currentEpochObservedJustifiedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch := by
  have forwardW := e.forwardReachable
    (fun x hx => (ctx.start x hx).symm ▸ Store.ForwardReachable.anchor ctx.anchored) k w receiver
  have reachedW := forwardW.reachable
  rcases call_observed_origin ctx calls with anchorCase | ⟨j, m, fcr', after', earlier, current,
      call', -, earlierOk, currentOk, slotLt, epochLt, same⟩
  · -- The anchor's finalized checkpoint is at the anchor epoch, which every store has reached.
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
    rw [anchorCase, anchorRun.finalizedCheckpointOk]
    exact UInt64.le_trans reachedW.anchor_le_finalized (reachedW.finalized_le_justified ctx.sound)
  -- The earlier call's start is more than a delay before this call's start.
  obtain ⟨slotM, beginM, slotMOk, -, beginMOk, timeM⟩ := ctx.atSlots j m call'.1
  obtain ⟨slotN, beginN, slotNOk, -, beginNOk, timeN⟩ := ctx.atSlots i n calls.1
  obtain rfl : slotM = earlier := Except.ok.inj (slotMOk.symm.trans earlierOk)
  obtain rfl : slotN = current := Except.ok.inj (slotNOk.symm.trans currentOk)
  have gap := fits.start_add_lt_of_lt ctx.slots slotLt beginMOk beginNOk
  have mBound : (e.world m).time ≤ limit := by omega
  -- The receiver's epoch is at least the call's, so after the earlier call's.
  obtain ⟨currentW, currentWOk⟩ := forwardW.exists_getCurrentSlot ctx.slots
  have slotLe := e.currentSlot_le_of_time_le ctx.start ctx.caller receiver afterCall upToDate
    currentOk currentWOk
  have epochLe : computeEpochAtSlot preset slotN ≤ computeEpochAtSlot preset currentW :=
    UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe))
  rw [same] at reads ⊢
  refine e.unrealized_epoch_le_justified_of_late sync ctx.slots ctx.positive ctx.window admitted
    ctx.anchored ctx.sound ctx.anchorSlot ctx.start ctx.roots agree ctx.caller receiver
    (by omega) bounded upToDate earlierOk currentWOk (UInt64.lt_of_lt_of_le epochLt epochLe) ?_
  -- The earlier call's store holds the pending root, so it reads the same as the call's store.
  intro older
  have read := reads older
  have reachedM := (ctx.forward m).reachable
  have nBound : (e.world n).time ≤ limit := by omega
  obtain ⟨boundary, finalBlock, boundaryOk, finalFound, finalLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock read
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((ctx.forward n).reachable.anchorSlot_le (UInt64.le_of_eq ctx.anchorSlot)
      finalFound) finalLe
  have known := reachedM.checkpoint_held ctx.sound (UInt64.le_of_eq ctx.anchorSlot) ctx.positive
    ctx.window (Execution.anchor_stateRoot_nonzero ctx.anchored ctx.start ctx.roots ctx.caller
      mBound) (checkpoint := ((e.world m).state u).unrealizedJustifiedCheckpoint) (by simp)
  exact Store.getCheckpointBlock_of_same_blocks reachedM
    (fun r left right one two => agree u ctx.caller u ctx.caller n m nBound mBound r left right
      one two) boundaryOk aboveAnchor known read

/-- An up-to-date honest receiver's justified epoch is at least a call's observed epoch. -/
theorem observed_epoch_le_justified_of_finality
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- The execution is synchronous with a delay `Δ`.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- Up to the limit, validated delayed blocks pass an honest receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to the limit, two honest stores hold the same block at each root they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- Up to the limit, each honest finalized checkpoint is on the chain of honest justified ones.
    (finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
      -- Take a justified or unrealized justified checkpoint of an honest store.
      ∀ second : Checkpoint, (second = ((e.world j).state b).justifiedCheckpoint ∨
        second = ((e.world j).state b).unrealizedJustifiedCheckpoint) →
      -- Its epoch is at or after the finalized epoch of an honest store.
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch →
      -- Its chain passes the finalized root at the finalized epoch.
      ((e.world j).state b).getCheckpointBlock second.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- An honest receiver `w`, at an event `k`.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ}
    -- Event `k` is at or after the time of the call.
    (afterCall : (e.world n).time ≤ (e.world k).time)
    -- Event `k` is at or before the limit.
    (bounded : (e.world k).time ≤ limit)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w)) :
    -- The call's observed epoch is at most the receiver's justified epoch.
    after.currentEpochObservedJustifiedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch := by
  refine observed_epoch_le_justified ctx sync admitted fits agree calls receiver afterCall bounded
    upToDate fun older => ?_
  have reachedW := (e.forwardReachable
    (fun x hx => (ctx.start x hx).symm ▸ Store.ForwardReachable.anchor ctx.anchored) k w
    receiver).reachable
  rcases call_observed_origin ctx calls with anchorCase | ⟨j, m, fcr', after', -, -, call', lt,
      -, -, -, -, same⟩
  · -- The anchor's finalized epoch is at most every honest finalized epoch.
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
    rw [anchorCase, anchorRun.finalizedCheckpointOk] at older
    exact absurd reachedW.anchor_le_finalized (UInt64.not_le.mpr older)
  -- Otherwise the earlier call's unrealized justified root reads the finalized checkpoint.
  have nBound : (e.world n).time ≤ limit := afterCall.trans bounded
  obtain ⟨before, timeLt⟩ := call_order ctx call'.1 calls.1 lt
  have mBound : (e.world m).time ≤ limit := Nat.le_of_lt (timeLt.trans_le nBound)
  rw [same] at older ⊢
  have read := finality w receiver u ctx.caller k m bounded mBound _ (.inr rfl)
    (UInt64.le_of_lt older)
  -- The call's store holds the earlier store's blocks, so it reads the same.
  obtain ⟨boundary, finalBlock, boundaryOk, finalFound, finalLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock read
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((ctx.forward m).reachable.anchorSlot_le (UInt64.le_of_eq ctx.anchorSlot)
      finalFound) finalLe
  obtain ⟨block, held⟩ := (ctx.forward m).reachable.checkpoint_held ctx.sound
    (UInt64.le_of_eq ctx.anchorSlot) ctx.positive ctx.window
    (Execution.anchor_stateRoot_nonzero ctx.anchored ctx.start ctx.roots ctx.caller mBound)
    (checkpoint := ((e.world m).state u).unrealizedJustifiedCheckpoint) (by simp)
  exact Store.getCheckpointBlock_of_same_blocks (ctx.forward n).reachable
    (fun r left right one two => agree u ctx.caller u ctx.caller m n mBound nBound r left right
      one two) boundaryOk aboveAnchor ⟨block, e.blocks_of_le before.le held⟩ read

/-- An honest receiver justified at a call's observed epoch holds the observed checkpoint. -/
theorem justified_eq_observed
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- Up to the limit, honest selected checkpoints of one epoch up to the horizon agree.
    {horizon : Epoch} (selected : SelectedCheckpointsAgree (e := e) horizon limit)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (callBound : (e.world n).time ≤ limit)
    -- An honest receiver `w`, at an event `k`.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ}
    -- Event `k` is at or before the limit.
    (bounded : (e.world k).time ≤ limit)
    -- The receiver's justified epoch is the call's observed epoch.
    (sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch =
      after.currentEpochObservedJustifiedCheckpoint.epoch)
    -- That epoch is at most the horizon.
    (inHorizon : ((e.world k).state w).justifiedCheckpoint.epoch ≤ horizon) :
    -- The receiver's justified checkpoint is the call's observed checkpoint.
    ((e.world k).state w).justifiedCheckpoint = after.currentEpochObservedJustifiedCheckpoint := by
  have reachedW := (e.forwardReachable
    (fun x hx => (ctx.start x hx).symm ▸ Store.ForwardReachable.anchor ctx.anchored) k w
    receiver).reachable
  rcases call_observed_origin ctx calls with anchorCase | ⟨j, m, fcr', after', -, -, call', lt,
      -, -, -, -, same⟩
  · -- At the anchor's epoch, the receiver's justified checkpoint is the anchor checkpoint.
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
    rw [anchorCase, anchorRun.finalizedCheckpointOk] at sameEpoch ⊢
    have notZero := anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots receiver bounded
    rcases reachedW.checkpoints_known ctx.sound (UInt64.le_of_eq ctx.anchorSlot) ctx.positive
        ctx.window (checkpoint := ((e.world k).state w).justifiedCheckpoint) (by simp) with
      ⟨-, hashed, -⟩ | ⟨later, -⟩ | zero
    · have epochEq : ((e.world k).state w).justifiedCheckpoint.epoch =
          getCurrentEpoch anchorState := sameEpoch
      rw [← epochEq, anchorRun.anchorRoot_eq hashed]
    · rw [sameEpoch] at later
      exact (UInt64.lt_irrefl _ later).elim
    · exact (notZero zero).elim
  -- Otherwise the observed checkpoint is an earlier call's pending one, selected in its store.
  have mBound : (e.world m).time ≤ limit :=
    Nat.le_of_lt ((call_order ctx call'.1 calls.1 lt).2.trans_le callBound)
  rw [same] at sameEpoch ⊢
  exact selected w receiver u ctx.caller k m bounded mBound _ _ (.inl rfl) (.inr rfl) sameEpoch
    inHorizon

/-- A near receiver justified from a call's source to target reads the source, or stores collide. -/
theorem justifiedRead_of_call
    -- The premises of the run of calls by the caller `u` hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- Up to the limit, honest justified checkpoints, realized or not, agree on epochs to `horizon`.
    {horizon : Epoch} (selected : SelectedCheckpointsAgree (e := e) horizon limit)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the run, at event `n`, turns the rule's store `fcr` into `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is by the limit.
    (callBound : (e.world n).time ≤ limit)
    -- Take the parent's root, the call's head and the parent block.
    {parentRoot head : Root} {parent : BeaconBlock preset fork}
    -- The call's source is on the parent's chain, at most two epochs before the parent's epoch.
    (onChain : SourceOnParentChain ((e.world n).state u)
      after.currentEpochObservedJustifiedCheckpoint parentRoot parent)
    -- The caller's store holds `parent` at the parent's root.
    (callerParent : ((e.world n).state u).blocks[parentRoot]? = some parent)
    -- In the caller's store, the call's head descends from the parent.
    (descends : ((e.world n).state u).isAncestor { root := head } { root := parentRoot } =
      .ok true)
    {target : Checkpoint}
    -- The caller's current target for the head is `target`.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- Checkpoints justified after the source's epoch and before the target's read the source.
    --
    -- Or two honest stores collide by the limit.
    (early : EarlyJustifiedReadsSource (e := e) parentRoot parent n limit
      after.currentEpochObservedJustifiedCheckpoint target)
    {last : ℕ}
    -- The time `last` is by the limit.
    (lastLe : last ≤ limit)
    -- Up to `last`, the other justified checkpoints of the target's epoch read the source.
    (callEpochReads : CallEpochJustifiedReadsSource (e := e) parentRoot parent n last limit
      after.currentEpochObservedJustifiedCheckpoint target)
    -- The receiver `w` is honest, with a head and a current epoch.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ} {receiverHead : ForkChoiceNode}
    {epoch : Epoch}
    -- The receiver's event `k` is at or after the call.
    (afterCall : (e.world n).time ≤ (e.world k).time)
    -- The receiver's event is by `last`.
    (receiveLast : (e.world k).time ≤ last)
    -- At event `k`, the receiver's store is up to date with its view.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's head is `receiverHead`.
    (receiverHeadOk : ((e.world k).state w).getHead config = .ok receiverHead)
    -- The receiver's store holds `parent` at the parent's root.
    (receiverParent : ((e.world k).state w).blocks[parentRoot]? = some parent)
    -- The receiver's head descends from the parent.
    (receiverDescends : ((e.world k).state w).isAncestor receiverHead { root := parentRoot } =
      .ok true)
    -- The receiver's current epoch is `epoch`.
    (epochOk : ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch)
    -- That epoch is at most two epochs after the parent's epoch.
    (near : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    -- The receiver's justified epoch is at least the source's epoch.
    (ordered : after.currentEpochObservedJustifiedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch)
    -- The receiver's justified epoch is at most the target's epoch.
    (notLate : ((e.world k).state w).justifiedCheckpoint.epoch ≤ target.epoch) :
    -- The receiver's justified block reads the source's root at the source's epoch.
    ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
      after.currentEpochObservedJustifiedCheckpoint.epoch =
        .ok after.currentEpochObservedJustifiedCheckpoint.root ∨
      -- Or two honest stores collide on one root by the limit.
      HonestCollision (e := e) limit := by
  have receiveBound := receiveLast.trans lastLe
  by_cases sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch =
      after.currentEpochObservedJustifiedCheckpoint.epoch
  · -- At the source's epoch, the receiver holds the source checkpoint itself.
    obtain ⟨callerEpoch, block, callerEpochOk, -, -⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
    have targetEpoch := Store.epoch_eq_of_getCurrentTarget callerEpochOk targetOk
    have inHorizon : ((e.world k).state w).justifiedCheckpoint.epoch ≤ horizon :=
      UInt64.le_trans (targetEpoch ▸ notLate)
        (bounded u ctx.caller n callerEpoch callBound callerEpochOk)
    rw [justified_eq_observed ctx selected calls callBound receiver receiveBound sameEpoch
      inHorizon]
    exact Execution.getCheckpointBlock_of_aboveParent ctx.anchored ctx.start ctx.anchorSlot
      ctx.positive ctx.caller receiver callBound receiveBound onChain receiverParent (.inr rfl)
  by_cases isTarget : ((e.world k).state w).justifiedCheckpoint = target
  · -- The call's current target reads the source through the caller's head chain.
    obtain ⟨justifiedBlock, justifiedHeld⟩ :=
      Store.held_of_isAncestor (Store.isAncestor_getHead receiverHeadOk)
    rw [isTarget] at justifiedHeld ordered ⊢
    exact Execution.getCheckpointBlock_of_currentTarget ctx.anchored ctx.start ctx.anchorSlot
      ctx.caller receiver callBound receiveBound onChain callerParent descends targetOk ordered
      justifiedHeld
  · -- Any other justified checkpoint is after the source's epoch.
    have after' : after.currentEpochObservedJustifiedCheckpoint.epoch <
        ((e.world k).state w).justifiedCheckpoint.epoch := by
      have le := UInt64.le_iff_toNat_le.mp ordered
      have ne : ((e.world k).state w).justifiedCheckpoint.epoch.toNat ≠
          after.currentEpochObservedJustifiedCheckpoint.epoch.toNat :=
        fun eq => sameEpoch (UInt64.toNat_inj.mp eq)
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    by_cases ofTarget : ((e.world k).state w).justifiedCheckpoint.epoch = target.epoch
    · -- At the target's epoch, it reads the source or two stores collide by the limit.
      exact callEpochReads w receiver k receiverHead epoch afterCall receiveLast upToDate
        receiverHeadOk receiverParent receiverDescends epochOk near after' ofTarget isTarget
    -- Before the target's epoch, the early read gives it.
    have before : ((e.world k).state w).justifiedCheckpoint.epoch < target.epoch :=
      UInt64.lt_of_le_of_ne notLate ofTarget
    exact early w receiver k receiverHead epoch afterCall receiveBound upToDate
      receiverHeadOk receiverParent receiverDescends epochOk near after' before

/-- The anchor block's epoch is the anchor state's. -/
private theorem anchor_epoch {store : Store preset fork}
    (reached : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot = anchorState.slot) {anchorRoot : Root}
    (hashed : hashTreeRoot anchorBlock = .ok anchorRoot) {be : Epoch}
    (read : store.getBlockEpoch anchorRoot = .ok be) : be = getCurrentEpoch anchorState := by
  obtain ⟨b, bFound, rfl⟩ := found_of_blockEpoch read
  obtain ⟨key, keyHash, aFound⟩ := reached.anchor_known
  obtain rfl : key = anchorRoot := Except.ok.inj (keyHash.symm.trans hashed)
  obtain rfl : b = anchorBlock := Option.some.inj (bFound.symm.trans aFound)
  rw [anchorSlot]
  rfl

/-- The anchor root has the recency facts against the anchor's finalized checkpoint.

They hold in any caller store by the limit. -/
private theorem anchor_recent (ctx : CallsCtx (e := e) anchor u events firstSlot limit) {n : ℕ}
    (bound : (e.world n).time ≤ limit) (E : ℕ) :
    Recent ((e.world n).state u) E anchor.finalizedCheckpoint
      anchor.finalizedCheckpoint.root := by
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
  have reached := (ctx.forward n).reachable
  have mono := e.anchor_unrealized_le ctx.start ctx.caller n
  rw [anchorRun.unrealizedJustifiedCheckpointOk] at mono
  have mono := UInt64.le_iff_toNat_le.mp mono
  dsimp only at mono
  rw [anchorRun.finalizedCheckpointOk]
  intro be beOk rec
  obtain rfl := anchor_epoch reached ctx.anchorSlot anchorRun.anchorRootOk beOk
  obtain ⟨key, keyHash, aFound⟩ := reached.anchor_known
  obtain rfl : key = anchorRun.anchorRoot := (anchorRun.anchorRoot_eq keyHash).symm
  dsimp only
  exact ⟨by omega, by omega, reached.getCheckpointBlock_anchor ctx.anchorSlot
    ctx.anchorBoundary (ctx.absent u ctx.caller n bound) aFound anchorRun.anchorRootOk⟩

/-- A finalized start within one epoch of the call is the anchor root.

That is in the run's first epoch, where the observed checkpoint is the anchor's. -/
private theorem finalized_recent (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    {n : ℕ} (bound : (e.world n).time ≤ limit) {slot : Slot}
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) {E E0 : ℕ}
    (hE : (computeEpochAtSlot preset slot).toNat = E)
    (before : (getCurrentEpoch anchorState).toNat < E0) (first : E0 ≤ E)
    {c : Checkpoint} (cAnchor : E = E0 → c = anchor.finalizedCheckpoint) :
    Recent ((e.world n).state u) E c ((e.world n).state u).finalizedCheckpoint.root := by
  have forward := ctx.forward n
  have reached := forward.reachable
  have nonzero := anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots ctx.caller bound
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
  intro be beOk rec
  by_cases same : ((e.world n).state u).finalizedCheckpoint = anchor.finalizedCheckpoint
  swap
  · -- Another finalized checkpoint is at least two epochs old, too old to be recent.
    exfalso
    obtain ⟨be', read, below, lag⟩ := forward.finalized_epoch_add_two_le ctx.anchored ctx.sound
      (UInt64.le_of_eq ctx.anchorSlot) ctx.slots ctx.positive ctx.window nonzero same epochOk
    obtain rfl := Except.ok.inj (beOk.symm.trans read)
    omega
  · rw [same] at beOk ⊢
    have beEq := anchor_epoch reached ctx.anchorSlot anchorRun.anchorRootOk
      (by rw [anchorRun.finalizedCheckpointOk] at beOk; exact beOk)
    subst beEq
    rw [cAnchor (by omega)]
    exact anchor_recent ctx bound E _ beOk rec

/-- The facts carried from call `j` at event `m` to the next call.

The observed checkpoint is before the call's epoch, and is the anchor's in the run's first epoch.

The confirmed root has the recency facts. -/
private def Facts (anchor : Store preset fork) (u : ValidatorIndex) (f j m : ℕ)
    (after : FastConfirmationStore) : Prop :=
  after.currentEpochObservedJustifiedCheckpoint.epoch.toNat + 1 ≤
      (f + j) / preset.SLOTS_PER_EPOCH.toNat ∧
    ((f + j) / preset.SLOTS_PER_EPOCH.toNat = f / preset.SLOTS_PER_EPOCH.toNat →
      after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint) ∧
    Recent ((e.world m).state u) ((f + j) / preset.SLOTS_PER_EPOCH.toNat)
      after.currentEpochObservedJustifiedCheckpoint after.confirmedRoot

/-- One call: from the facts of the call before it, the facts of its observed checkpoint. -/
private theorem start_recent
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (bound : (e.world n).time ≤ limit)
    -- The call before it, if any and by the limit, carries its facts.
    (prev : ∀ j, i = j + 1 → ∀ m fcr',
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m fcr' fcr →
      (e.world m).time ≤ limit → Facts (e := e) anchor u firstSlot.toNat j m fcr) :
    -- The observed checkpoint's epoch is before the call's epoch.
    after.currentEpochObservedJustifiedCheckpoint.epoch.toNat + 1 ≤
        (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat ∧
      -- In the run's first epoch, the observed checkpoint is the anchor's finalized checkpoint.
      ((firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat =
          firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat →
        after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint) ∧
      -- Every start the call may select, kept, finalized or observed, has the recency facts.
      ∀ (head : ForkChoiceNode) (slot : Slot) (start : Root),
        ((e.world n).state u).getHead config = .ok head →
        ((e.world n).state u).getCurrentSlot config = .ok slot →
        ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot head.root
          slot start →
        Recent ((e.world n).state u) ((firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat)
          after.currentEpochObservedJustifiedCheckpoint start := by
  have forward := ctx.forward n
  have reached := forward.reachable
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
  have before := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
  simp only [computeEpochAtSlot, UInt64.toNat_div] at before
  obtain ⟨slotN, slotNOk, slotNNat, -⟩ := call_slot ctx calls.1
  have hE : (computeEpochAtSlot preset slotN).toNat =
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div, slotNNat]
  have first : firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
  have rel : (after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint ∧
        fcr.confirmedRoot = anchor.finalizedCheckpoint.root) ∨
      ∃ j m fcr', i = j + 1 ∧
        CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m fcr' fcr ∧ m < n ∧
        (e.world m).time ≤ limit ∧ Facts (e := e) anchor u firstSlot.toNat j m fcr ∧
        ((isStartSlotAtEpoch preset slotN = .ok true ∧
            after.currentEpochObservedJustifiedCheckpoint =
              ((e.world m).state u).unrealizedJustifiedCheckpoint ∧
            (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat =
              (firstSlot.toNat + j) / preset.SLOTS_PER_EPOCH.toNat + 1) ∨
          (isStartSlotAtEpoch preset slotN = .ok false ∧
            after.currentEpochObservedJustifiedCheckpoint =
              fcr.currentEpochObservedJustifiedCheckpoint ∧
            (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat =
              (firstSlot.toNat + j) / preset.SLOTS_PER_EPOCH.toNat)) := by
    cases i with
    | zero =>
      obtain ⟨rfl, cEq⟩ := call_zero ctx.long calls
      exact .inl ⟨cEq, rfl⟩
    | succ j =>
      obtain ⟨m, fcr', prevCall, mn, tlt, slot', slot'Ok, -, cases'⟩ := call_succ ctx calls
      obtain rfl : slotN = slot' := Except.ok.inj (slotNOk.symm.trans slot'Ok)
      have facts := prev j rfl m fcr' prevCall (by omega)
      refine .inr ⟨j, m, fcr', rfl, prevCall, mn, by omega, facts, ?_⟩
      have succ : (firstSlot.toNat + j + 1) / preset.SLOTS_PER_EPOCH.toNat =
          (firstSlot.toNat + j) / preset.SLOTS_PER_EPOCH.toNat +
            if (firstSlot.toNat + j + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 then 1 else 0 := by
        rw [Nat.succ_div]
        simp [Nat.dvd_iff_mod_eq_zero]
      rw [← Nat.add_assoc]
      rcases cases' with ⟨st, cEq⟩ | ⟨st, cEq⟩
      · have st' := st
        rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq, slotNNat,
          ← Nat.add_assoc] at st'
        simp only [st', ↓reduceIte] at succ
        exact .inl ⟨st, cEq, succ⟩
      · have st' := st
        rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not, slotNNat,
          ← Nat.add_assoc] at st'
        simp only [st', ↓reduceIte, Nat.add_zero] at succ
        exact .inr ⟨st, cEq, succ⟩
  have cFacts : after.currentEpochObservedJustifiedCheckpoint.epoch.toNat + 1 ≤
        (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat ∧
      ((firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat =
          firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat →
        after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint) := by
    rcases rel with ⟨cEq, -⟩ |
        ⟨j, m, fcr', rfl, prevCall, mn, mb, ⟨cb, ca, -⟩, ⟨-, cEq, eEq⟩ | ⟨-, cEq, eEq⟩⟩
    · rw [cEq, anchorRun.finalizedCheckpointOk]
      exact ⟨by dsimp only; omega, fun _ => rfl⟩
    · obtain ⟨slotM, slotMOk, slotMNat, -⟩ := call_slot ctx prevCall.1
      have epochM : ((e.world m).state u).getCurrentStoreEpoch config =
          .ok (computeEpochAtSlot preset slotM) := by
        simp [Store.getCurrentStoreEpoch, slotMOk, bind, Except.bind, pure, Except.pure]
      have le := UInt64.le_iff_toNat_le.mp ((ctx.forward m).justified_epoch_le_current ctx.sound
        ctx.slots (UInt64.le_of_eq ctx.anchorSlot) epochM).2
      simp only [computeEpochAtSlot, UInt64.toNat_div, slotMNat] at le
      have firstJ : firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
          (firstSlot.toNat + j) / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
      rw [cEq]
      exact ⟨by omega, fun h => absurd h (by omega)⟩
    · rw [cEq]
      exact ⟨by omega, fun h => ca (by omega)⟩
  refine ⟨cFacts.1, cFacts.2, ?_⟩
  intro head slot start headOk slotOk selects
  obtain rfl : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  rcases selects.eq_or with ⟨rfl, -, safe⟩ | rfl | ⟨rfl, atStart, -, ujHead⟩
  · -- The kept root: the previous call's facts, carried by the unrealized order and the blocks.
    rcases rel with ⟨cEq, rootEq⟩ | ⟨j, m, fcr', rfl, prevCall, mn, mb, ⟨-, -, recJ⟩, rest⟩
    · rw [rootEq, cEq]
      exact anchor_recent ctx bound _
    · intro be beOk rec
      have reachedM := (ctx.forward m).reachable
      obtain ⟨be', beOk'⟩ := root_known reachedM ctx.sound ctx.anchorSlot ctx.positive
        ctx.window (anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots ctx.caller mb)
        prevCall.2.2
      obtain rfl : be = be' :=
        Except.ok.inj (beOk.symm.trans (e.getBlockEpoch_of_le mn.le beOk'))
      have mono := UInt64.le_iff_toNat_le.mp (e.unrealizedJustified_epoch_le_of_le u mn.le)
      rcases rest with ⟨st, cEq, eEq⟩ | ⟨st, cEq, eEq⟩
      · obtain ⟨Q, -, -⟩ := recJ be beOk' (by omega)
        have T := chainSafe_read (safe st)
        rw [cEq] at T ⊢
        exact ⟨by omega, by omega, T⟩
      · obtain ⟨Q, R, T⟩ := recJ be beOk' (by omega)
        rw [cEq]
        exact ⟨by omega, by omega,
          Store.getCheckpointBlock_of_blocks (fun found => e.blocks_of_le mn.le found) T⟩
  · -- The finalized root.
    exact finalized_recent ctx bound slotNOk hE before first cFacts.2
  · -- The observed root: its checkpoint is the head's unrealized justification.
    rcases rel with ⟨cEq, -⟩ |
        ⟨j, m, fcr', rfl, prevCall, mn, mb, -, ⟨-, cEq, eEq⟩ | ⟨st, -, -⟩⟩
    · rw [cEq]
      exact anchor_recent ctx bound _
    · have reachedM := (ctx.forward m).reachable
      rcases reachedM.checkpoints_known ctx.sound (UInt64.le_of_eq ctx.anchorSlot) ctx.positive
          ctx.window (checkpoint := ((e.world m).state u).unrealizedJustifiedCheckpoint)
          (by simp) with ⟨epochEq, hash, -⟩ | ⟨lt, -⟩ | zero
      · have same : after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint :=
          calc after.currentEpochObservedJustifiedCheckpoint
              = ⟨((e.world m).state u).unrealizedJustifiedCheckpoint.epoch,
                  ((e.world m).state u).unrealizedJustifiedCheckpoint.root⟩ := by rw [cEq]
            _ = anchor.finalizedCheckpoint := by
              rw [epochEq, ← anchorRun.anchorRoot_eq hash, anchorRun.finalizedCheckpointOk]
        rw [same]
        exact anchor_recent ctx bound _
      · rw [← cEq] at lt
        intro be beOk rec
        rcases reached.getCheckpointBlock_of_unrealizedJustification ctx.sound
            (UInt64.le_of_eq ctx.anchorSlot) ctx.positive ctx.window
            (Store.unrealizedJustification_found ujHead) lt with
          ⟨read, -⟩ | zero
        · obtain ⟨b, bFound, bLe, self⟩ :=
            Store.getCheckpointBlock_self ctx.positive read
          obtain ⟨b', bFound', rfl⟩ := found_of_blockEpoch beOk
          obtain rfl : b' = b := Option.some.inj (bFound'.symm.trans bFound)
          have := UInt64.le_iff_toNat_le.mp (forward.unrealizedJustification_epoch_le ctx.sound
            ctx.positive ctx.slots (Store.unrealizedJustification_found ujHead))
          exact ⟨by omega, by omega, self⟩
        · exact absurd zero
            (anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots ctx.caller bound)
      · exact absurd zero
          (anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots ctx.caller mb)
    · exact absurd (atStart.symm.trans st) (by simp)

/-- One call keeps the facts. -/
private theorem facts_step
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (bound : (e.world n).time ≤ limit)
    -- The call before it, if any and by the limit, carries its facts.
    (prev : ∀ j, i = j + 1 → ∀ m fcr',
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m fcr' fcr →
      (e.world m).time ≤ limit → Facts (e := e) anchor u firstSlot.toNat j m fcr) :
    -- The call carries the facts to the next call.
    Facts (e := e) anchor u firstSlot.toNat i n after := by
  obtain ⟨cb, ca, startRec⟩ := start_recent ctx calls bound prev
  refine ⟨cb, ca, ?_⟩
  obtain ⟨head, slot, start, headOk, slotOk, selects, result⟩ :=
    Store.onFastConfirmation_checked calls.2.2
  have startFacts := startRec head slot start headOk slotOk selects
  obtain ⟨slotN, slotNOk, slotNNat, -⟩ := call_slot ctx calls.1
  obtain rfl : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  have hE : (computeEpochAtSlot preset slotN).toNat =
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div, slotNNat]
  rcases result with same | ⟨-, checked, source, chain, later, -, walked, confirmed⟩
  · rw [same]
    exact startFacts
  · exact root_recent (ctx.forward n) ctx.sound ctx.positive ctx.slots
      (UInt64.le_of_eq ctx.anchorSlot) slotOk hE cb startFacts checked walked
      (confirmed _ (by simp))

/-- Every call by the limit has the facts, by induction over the calls. -/
private theorem facts (ctx : CallsCtx (e := e) anchor u events firstSlot limit) :
    ∀ i n fcr after,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      (e.world n).time ≤ limit → Facts (e := e) anchor u firstSlot.toNat i n after := by
  intro i
  induction i with
  | zero =>
    intro n fcr after calls bound
    exact facts_step ctx calls bound (fun j h => absurd h (by omega))
  | succ j ih =>
    intro n fcr after calls bound
    refine facts_step ctx calls bound (fun j' h m fcr' c b => ?_)
    obtain rfl : j' = j := by omega
    exact ih m fcr' fcr c b

end Calls

/-- The balance source of a call is on the chain of each walked member's parent. -/
theorem sourceOnParentChain_of_walk
    -- The anchor's store.
    {anchor : Store preset fork}
    -- Every honest store starts at the anchor's store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- An epoch has at least two slots.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The ring of block roots covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    {limit : ℕ} (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Up to the limit, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit)
    -- The caller is honest; its calls are at the events of a list, from a first slot.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- The anchor state's epoch is before the epoch of the first slot.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- Call `i` is at the start of the slot `i` slots after the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (nBound : (e.world n).time ≤ limit)
    -- The head, the slot, the start, and the roots of the walk.
    {head : ForkChoiceNode} {slot : Slot} {startRoot : Root} {chain later : List Root}
    -- The caller's store computes the head.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The call selects the start.
    (selects : ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot
      head.root slot startRoot)
    -- The stored root passes the checkpoint tests of the walk from the start.
    (checked : ((e.world n).state u).FastConfirmationChecked config after head.root startRoot
      after.confirmedRoot)
    -- The accepted walk from the start to the head passes `chain`, then the stored root.
    (walked : ((e.world n).state u).getAncestorRoots head.root startRoot =
      .ok (chain ++ after.confirmedRoot :: later)) :
    -- Take each walked member whose block and parent's block the store holds.
    ∀ member ∈ chain ++ [after.confirmedRoot], ∀ (block parent : BeaconBlock preset fork),
      ((e.world n).state u).block member = .ok block →
      ((e.world n).state u).block block.parentRoot = .ok parent →
      -- The observed checkpoint is on the parent's chain, in its epoch or one of the two before.
      SourceOnParentChain ((e.world n).state u) after.currentEpochObservedJustifiedCheckpoint
        block.parentRoot parent := by
  -- The proof carries recency facts of the stored root from call to call.
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  have ctx : CallsCtx (e := e) anchor u events firstSlot limit :=
    ⟨anchorCtx, sound, slots, positive, long, window, roots, absent, caller, anchorEpochBefore,
      atSlots⟩
  obtain ⟨below, -, startRec⟩ := start_recent ctx calls nBound
    (fun j _ m fcr' c b => facts ctx j m fcr' fcr c b)
  obtain ⟨slotN, slotNOk, slotNNat, -⟩ := call_slot ctx calls.1
  obtain rfl : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  have hE : (computeEpochAtSlot preset slotN).toNat =
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div, slotNNat]
  intro member mem block parent blockOk parentOk
  exact parent_source (ctx.forward n) slots (UInt64.le_of_eq anchorSlot) slotNOk hE below
    (startRec head slotN startRoot headOk slotNOk selects) checked walked mem blockOk parentOk

/-! ## The call invariant -/

/-- The call invariant of the root that a call of one validator stores. -/
def CallInvariant (margin limit : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ)
    (root : Root) : Prop :=
  -- The up-to-date honest heads descend from the root from the next slot to the horizon.
  (∀ slot next following, ((e.world n).state u).getCurrentSlot config = .ok slot →
    addChecked slot 1 = .ok next →
    computeTimeAtSlotMs config genesisTimeMs next = .ok following →
    HonestHeadsCover (e := e) root following.toNat (limit + 1)) ∧
  -- If the root is of the current epoch or the one before, an ancestor of it is too.
  --
  -- That ancestor covers the honest heads from the start of the current epoch.
  (∀ epoch rootEpoch, ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
    ((e.world n).state u).getBlockEpoch root = .ok rootEpoch →
    epoch.toNat ≤ rootEpoch.toNat + 1 →
    ∃ (historical : Root) (historicalEpoch : Epoch) (epochStart : Slot) (epochStartTime : UInt64),
      ((e.world n).state u).isAncestor { root } { root := historical } = .ok true ∧
      ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch ∧
      epoch.toNat ≤ historicalEpoch.toNat + 1 ∧
      computeStartSlotAtEpoch preset epoch = .ok epochStart ∧
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime ∧
      HonestHeadsCover (e := e) historical epochStartTime.toNat (limit + 1)) ∧
  -- A root of the current epoch passes the target checks of the call, covered to the horizon.
  (∀ epoch, ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
    ((e.world n).state u).getBlockEpoch root = .ok epoch →
    TargetChecked (e := e) margin anchorRoot u n epoch root (limit + 1))

/-- The evidence alternatives of the call step, in its order. -/
def Bad {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    (limit : ℕ) : Prop :=
  HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
    CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
    CrossStoreJustifiedEvidence (e := e) pre limit ∨ HeldStateFinalityEvidence (e := e) pre limit

/-- The facts that the walk reads up to the horizon.

Three hold once the evidence alternatives are split off.

The quorum drift follows from the parameters. -/
structure Good (horizon : Epoch) (limit : ℕ) : Prop where
  agree : SelectedCheckpointsAgree (e := e) horizon limit
  finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
    ∀ second : Checkpoint, (second = ((e.world j).state b).justifiedCheckpoint ∨
      second = ((e.world j).state b).unrealizedJustifiedCheckpoint) →
    ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch →
    ((e.world j).state b).getCheckpointBlock second.root
      ((e.world i).state a).finalizedCheckpoint.epoch =
        .ok ((e.world i).state a).finalizedCheckpoint.root
  blocks : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
    ∀ (r : Root) (left right : BeaconBlock preset fork),
    ((e.world i).state a).blocks[r]? = some left →
    ((e.world j).state b).blocks[r]? = some right → left = right
  quorum : QuorumDriftWithin (e := e) horizon limit

/-- The premises of the call step that do not depend on the call.

They extend the premises of the run of calls. -/
structure StepCtx {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (Δ : ℕ) (anchor : Store preset fork) (limit : ℕ) (horizon anchorEpoch : Epoch)
    (u : ValidatorIndex) (events : List ℕ) (firstSlot : Slot) : Prop
    extends CallsCtx (e := e) anchor u events firstSlot limit, DutyCtx (e := e) Δ limit where
  bls : checks = .bls
  anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs
  minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat
  exitWindow : preset.SeedLookaheadAtLeastThree
  ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon
  weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17)
  supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit
  half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100
  maxAligned : MaxEffectiveBalancesAligned preset
  incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  votes : ValidatedDutyVotes (e := e) limit
  windows : AssignmentWindowAgreement (e := e) limit
  fit : config.CommitteeWindowsFit preset
  anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch
  increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0
  bounded : HonestStoreEpochsBounded (e := e) horizon limit
  unslashed : HonestCountedStatesUnslashed (e := e) limit
  ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit
  scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17)
  parameters : DirectSafety.Parameters preset
  genesis : Genesis config checks g
  heldEarly : HeldStatesBeforeUpgrade (e := e) limit
  enough : HeldRunStakeFloor (e := e) pre horizon limit
  terminal : HeldTerminalStakeFloor (e := e) horizon limit
  pinned : JustifiedPinned (e := e) anchorEpoch 0 0 limit
  signedAll : JustifiedHonestlySigned (e := e) anchorEpoch 0 limit
  included : TargetIncluded (e := e) limit
  stale : StaleHeadVotersInWindow (e := e) limit
  reference : ∃ x ∈ J, ∃ m, ∃ referenceSlot finish : Slot, limit ≤ (e.world m).time ∧
    UpToDate config checks sources (e.world m).time ((e.world m).view x)
      ((e.world m).state x) ∧
    ((e.world m).state x).getCurrentSlot config = .ok referenceSlot ∧
    subChecked referenceSlot 1 = .ok finish
  confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot
  upToDate : ∀ n ∈ events, UpToDate config checks sources (e.world n).time
    ((e.world n).view u) ((e.world n).state u)

/-- A balance source no later than a held parent's epoch has its registry within the limit. -/
private theorem source_within
    -- The delay, the anchor's store, the limit, the horizon and the anchor's justified epoch.
    {Δ : ℕ} {anchor : Store preset fork} {limit : ℕ}
    {horizon anchorEpoch : Epoch}
    -- A run of states to the anchor state, the caller, its events and its first slot.
    {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- An event at or before the limit.
    {n : ℕ} (nBound : (e.world n).time ≤ limit)
    -- A checkpoint and a source of balances.
    {checkpoint : Checkpoint} {source : BeaconState preset fork}
    -- The caller's store at event `n` reads the source as the checkpoint's state.
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    -- A parent root and its block.
    {parent : Root} {parentBlock : BeaconBlock preset fork}
    -- The store holds the parent's block.
    (parentOk : ((e.world n).state u).block parent = .ok parentBlock)
    -- The checkpoint's epoch is at most the epoch of the parent's block.
    (notAfter : checkpoint.epoch.toNat ≤ (computeEpochAtSlot preset parentBlock.slot).toNat) :
    -- The source's registry is within the limit.
    source.RegistryWithinLimit := by
  -- From Gloas the anchor's room bounds it.
  by_cases gloas : .glamsterdam ≤ fork
  swap
  · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) source
  have forward := ctx.forward n
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq ctx.anchorSlot
  obtain ⟨now, nowOk, blocksLe, -⟩ := forward.slots_le_current ctx.slots anchorLe
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset now) := by
    simp [Store.getCurrentStoreEpoch, nowOk, bind, Except.bind, pure, Except.pure]
  have nowLe := ctx.bounded u ctx.caller n _ nBound epochOk
  have blockLe := forward.blockState_epoch_le_current ctx.slots anchorLe epochOk
  have found := Store.checkpointState_ok_iff.mp sourceOk
  have size := (forward.reachable.validators_size_le_of_gloas gloas).2 _ source found
  -- The source is within the horizon: at a held block's epoch, or at its checkpoint's.
  have sourceLe : getCurrentEpoch source ≤ horizon := by
    obtain ⟨base, startSlot, baseHeld, startOk, kept⟩ :=
      forward.reachable.checkpointStatesFromBlocks found
    rcases kept with ⟨-, rfl⟩ | ⟨-, _, -, processed⟩
    · exact UInt64.le_trans (blockLe _ _ baseHeld) nowLe
    have sourceEpoch : getCurrentEpoch source = checkpoint.epoch := by
      rw [getCurrentEpoch, (processSlots_slot processed).2]
      exact computeEpochAtSlot_computeStartSlotAtEpoch
        (UInt64.lt_iff_toNat_lt.mpr ctx.positive) startOk
    have parentLe :=
      UInt64.le_iff_toNat_le.mp (blocksLe _ _ (Store.block_ok_iff.mp parentOk))
    have parentEpochLe : (computeEpochAtSlot preset parentBlock.slot).toNat ≤
        (computeEpochAtSlot preset now).toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right parentLe
    rw [sourceEpoch, UInt64.le_iff_toNat_le]
    exact Nat.le_trans notAfter (Nat.le_trans parentEpochLe (UInt64.le_iff_toNat_le.mp nowLe))
  exact registryWithinLimit_of_anchorRoom size sourceLe (ctx.room gloas)

/-! ## The walk of a call -/

/-- Each call is of an epoch after the anchor's. -/
theorem anchorStateEpoch_lt_call {Δ : ℕ} {anchor : Store preset fork} {limit : ℕ}
    -- The horizon, the anchor epoch, a run `pre` to the anchor state, the caller and its events.
    {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    {i n : ℕ} {slot : Slot}
    -- The call of index `i` is at event `n`.
    (event : events[i]? = some n)
    -- The caller reads the current slot `slot` there.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) :
    -- The anchor state's epoch is before the epoch of that slot.
    getCurrentEpoch anchorState < computeEpochAtSlot preset slot := by
  obtain ⟨slot', -, slotOk', index, -, -⟩ := ctx.atSlots i n event
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  have before := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
  simp only [computeEpochAtSlot, UInt64.toNat_div] at before
  apply UInt64.lt_iff_toNat_lt.mpr
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  exact before.trans_le (Nat.div_le_div_right (by omega))

/-- The checkpoint inputs of a call that confirms a walked root. -/
theorem walk_inputs [DecidablePred (· ∈ J)]
    -- The delay, the anchor's store, the limit, the horizon and the anchor's justified epoch.
    {Δ : ℕ} {anchor : Store preset fork}
    {limit : ℕ} {horizon anchorEpoch : Epoch}
    -- A run of states to the anchor state, the caller, its events and its first slot.
    {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (nBound : (e.world n).time ≤ limit)
    -- The head, the slot, the start, the source of balances, and the roots of the walk.
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {source : BeaconState preset fork}
    {chain later : List Root}
    -- The caller's store computes the head.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The call selects the start.
    (selects : ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot
      head.root slot start)
    -- The stored root passes the checkpoint tests of the walk from the start.
    (checked : ((e.world n).state u).FastConfirmationChecked config after head.root start
      after.confirmedRoot)
    -- The source is the state of the call's observed checkpoint.
    (sourceOk : ((e.world n).state u).checkpointState
      after.currentEpochObservedJustifiedCheckpoint = .ok source)
    -- The walk from the start to the head passes `chain`, then the stored root.
    (walked : ((e.world n).state u).getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later))
    -- Each root of `chain`, and the stored root, is one-confirmed with the source.
    (confirmedAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ((e.world n).state u).isOneConfirmed config (optimistic n) head.root source
        (((e.world n).state u).tallyVotes source) member = .ok true)
    -- The call's assumed obligations hold, with no margin.
    (obligations : CallObligations (e := e) 0 limit u optimistic n fcr after)
    -- The start has the call invariant, with no margin.
    (startInv : CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n start) :
    -- The call has the checkpoint inputs for the stored root from the start.
    CallCheckpointInputs (e := e) 0 anchor.finalizedCheckpoint.root u n after head start
      after.confirmedRoot := by
  obtain ⟨rootBlock, -, rootFound, -, -⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots (member := after.confirmedRoot) walked (by simp)
      (by simp)
  have headAbove := (Store.parentRoot_of_getAncestorRoots walked rootFound).2.1
  have forward := e.forwardReachable
    (fun x hx => (ctx.start x hx).symm ▸ Store.ForwardReachable.anchor ctx.anchored) n u
    ctx.caller
  refine ⟨checked, headAbove, ?_, ?_, ?_, ?_⟩
  · -- The call's count bounds give its reserved count off the epoch's first slot.
    --
    -- The count bounds give the honest count.
    intro slot' slotOk' inside pulled anc fin target pulledOk targetOk ancOk finOk finAnchor
    have bounds := (obligations head slot start source chain later headOk slotOk selects
      sourceOk walked).1 slot' pulled anc fin target slotOk' inside pulledOk targetOk ancOk
      finOk finAnchor
    have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
      have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := ctx.exitWindow
      omega
    exact Execution.honestTargetVotes_of_byzantineStakeAtMost ctx.anchored ctx.start
      (UInt64.le_of_eq ctx.anchorSlot) ctx.sound ctx.maxAligned ctx.slots
      ctx.minLookahead maxLookahead (by have := ctx.ring; omega) ctx.stale ctx.increment ctx.caller
      nBound ⟨head, headOk, rfl⟩ bounds
  · -- The start's checked target is covered up to `limit + 1`, so up to the next instant.
    intro epoch currentOk startOk
    obtain ⟨k, before, origin, rootOk, originOk, below, checkedOrigin, cover⟩ :=
      startInv.2.2 epoch currentOk startOk
    exact ⟨k, before, origin, rootOk, originOk, below, checkedOrigin,
      honestHeadsCover_mono cover le_rfl (by omega)⟩
  -- At the epoch's first slot the root is of an earlier epoch, as none of that epoch is confirmed.
  --
  · -- At an epoch start no walked root of the current epoch is one-confirmed.
    intro slot' epoch rootEpoch slotOk' boundary currentOk rootOk same
    have sameSlot : slot' = slot := Except.ok.inj (slotOk'.symm.trans slotOk)
    subst slot'
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk currentOk
    subst rootEpoch
    have inside := not_start_of_confirmed forward ctx.slots
      (UInt64.le_of_eq ctx.anchorSlot) slotOk rootOk (confirmedAll _ (by simp))
    rw [boundary] at inside
    cases inside
  · -- Each call is at or after the first slot, so in epoch 2 or later and after the anchor's.
    intro epoch currentOk
    obtain ⟨slot', -, slotOk', index, -, -⟩ := ctx.atSlots i n calls.1
    have sameSlot : slot' = slot := Except.ok.inj (slotOk'.symm.trans slotOk)
    subst slot'
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk currentOk
    have mono : (computeEpochAtSlot preset firstSlot).toNat ≤
        (computeEpochAtSlot preset slot).toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right (by omega)
    have two := UInt64.le_iff_toNat_le.mp ctx.confirmationEpoch
    refine ⟨UInt64.lt_iff_toNat_lt.mpr ?_, anchorStateEpoch_lt_call ctx calls.1 slotOk⟩
    simp only [GENESIS_EPOCH, UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one] at two ⊢
    simp only [UInt64.toNat_ofNat] at two
    omega

/-- A call that confirms a walked root keeps the call invariant for that root. -/
theorem walk_invariant [DecidablePred (· ∈ J)]
    -- The delay, the anchor's store, the limit, the horizon and the anchor's justified epoch.
    {Δ : ℕ} {anchor : Store preset fork}
    {limit : ℕ} {horizon anchorEpoch : Epoch}
    -- A run of states to the anchor state, the caller, its events and its first slot.
    {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The head, the slot, the start, the source of balances, and the roots of the walk.
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {source : BeaconState preset fork}
    {chain later : List Root}
    -- The caller's store computes the head.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The stored root passes the checkpoint tests of the walk from the start.
    (checked : ((e.world n).state u).FastConfirmationChecked config after head.root start
      after.confirmedRoot)
    -- The walk from the start to the head passes `chain`, then the stored root.
    (walked : ((e.world n).state u).getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later))
    -- Each root of `chain`, and the stored root, is one-confirmed with the source.
    (confirmedAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ((e.world n).state u).isOneConfirmed config (optimistic n) head.root source
        (((e.world n).state u).tallyVotes source) member = .ok true)
    -- The start has the call invariant, with no margin.
    (startInv : CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n start)
    -- The call has the checkpoint inputs for the stored root from the start.
    (inputs : CallCheckpointInputs (e := e) 0 anchor.finalizedCheckpoint.root u n after head
      start after.confirmedRoot)
    -- Up-to-date honest heads descend from the stored root from the call to the limit.
    (rootCovers : HonestHeadsCover (e := e) after.confirmedRoot (e.world n).time (limit + 1)) :
    -- The stored root has the call invariant, with no margin.
    CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n after.confirmedRoot := by
  obtain ⟨epoch, slot', rootEpoch, startEpoch, epochOk, slotOk', rootEpochOk, startEpochOk,
    recent, cases⟩ := checked
  have sameSlot : slot' = slot := Except.ok.inj (slotOk'.symm.trans slotOk)
  subst slot'
  obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
  have rootAbove := Store.isAncestor_terminal_of_getAncestorRoots walked
    (by simp : after.confirmedRoot ∈ chain ++ after.confirmedRoot :: later)
  obtain ⟨startBlock, startHeld, -⟩ := found_of_blockEpoch startEpochOk
  have member : n ∈ events := List.mem_of_getElem? calls.1
  obtain ⟨callSlot, begin, callSlotOk, -, beginOk, atSlot⟩ := ctx.atSlots i n calls.1
  have sameCall : callSlot = slot := Except.ok.inj (callSlotOk.symm.trans slotOk)
  subst callSlot
  refine ⟨?_, ?_, ?_⟩
  · -- The root covers honest heads from the call on, so from the next slot's start.
    intro readSlot next following readOk nextOk followingOk
    have sameRead : readSlot = slot := Except.ok.inj (readOk.symm.trans slotOk)
    subst readSlot
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    obtain ⟨time, timeOk, -, timeLe⟩ := exists_timeAtSlotMs_of_le (slot := slot) (last := next)
      (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one] at nextNat; omega))
      followingOk
    obtain rfl : time = begin := Except.ok.inj (timeOk.symm.trans beginOk)
    exact honestHeadsCover_mono rootCovers
      (by rw [atSlot]; exact UInt64.le_iff_toNat_le.mp timeLe) le_rfl
  · -- The start's recent historical root is below the root too, since the start is below it.
    intro epoch readRootEpoch currentOk readRootOk _
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk currentOk
    obtain ⟨historical, historicalEpoch, epochStart, epochStartTime, above, historicalOk,
      historicalRecent, epochStartOk, epochStartTimeOk, cover⟩ :=
      startInv.2.1 _ startEpoch currentOk startEpochOk recent
    obtain ⟨_, found, -⟩ := found_of_blockEpoch historicalOk
    exact ⟨historical, historicalEpoch, epochStart, epochStartTime,
      Store.isAncestor_trans startHeld found rootAbove above,
      historicalOk, historicalRecent, epochStartOk, epochStartTimeOk, cover⟩
  · intro epoch currentOk readRootOk
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk currentOk
    have rootSame : rootEpoch = computeEpochAtSlot preset slot :=
      Except.ok.inj (rootEpochOk.symm.trans readRootOk)
    -- The root here is of the current epoch.
    --
    -- The start's checked origin serves if the start is of that epoch.
    by_cases startSame : startEpoch = computeEpochAtSlot preset slot
    · -- The start's checked origin is below the root.
      obtain ⟨k, before, origin, -, originOk, below, checkedOrigin, cover⟩ :=
        startInv.2.2 _ currentOk (startSame ▸ startEpochOk)
      obtain ⟨_, found, -⟩ := found_of_blockEpoch originOk
      exact ⟨k, before, origin, readRootOk, originOk,
        Store.isAncestor_trans startHeld found rootAbove below,
        checkedOrigin, cover⟩
    · -- Otherwise the root is its own origin, checked by this call.
      have target : ((e.world n).state u).willCurrentTargetBeJustified config head.root =
          .ok true := by
        rcases cases with old | current
        · exact False.elim (old.2.1 rootSame)
        · exact current.2.1 rootSame startSame
      have forward := e.forwardReachable
        (fun x hx => (ctx.start x hx).symm ▸ Store.ForwardReachable.anchor ctx.anchored) n u
        ctx.caller
      have inside := not_start_of_confirmed forward ctx.slots
        (UInt64.le_of_eq ctx.anchorSlot) slotOk readRootOk (confirmedAll _ (by simp))
      obtain ⟨_, found, -⟩ := found_of_blockEpoch readRootOk
      exact ⟨n, le_rfl, after.confirmedRoot, readRootOk, readRootOk,
        Store.isAncestor_self found,
        Or.inr ⟨head, ctx.upToDate n member, currentOk, headOk, target, inputs.2.1,
          inputs.2.2.1 slot slotOk inside, slot, begin, slotOk, beginOk, atSlot⟩, rootCovers⟩

/-- The root a confirming call stores, read from its accepted walk, is held from the call. -/
theorem walk_holds [DecidablePred (· ∈ J)]
    -- The delay, the anchor's store, the limit, the horizon and the anchor's justified epoch.
    {Δ : ℕ} {anchor : Store preset fork}
    {limit : ℕ} {horizon anchorEpoch : Epoch}
    -- A run of states to the anchor state, the caller, its events and its first slot.
    {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (nBound : (e.world n).time ≤ limit)
    -- The head, the slot, the start, the source of balances, and the roots of the walk.
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {source : BeaconState preset fork}
    {chain later : List Root}
    -- The caller's store computes the head.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The call selects the start.
    (selects : ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot
      head.root slot start)
    -- The stored root passes the checkpoint tests of the walk from the start.
    (checked : ((e.world n).state u).FastConfirmationChecked config after head.root start
      after.confirmedRoot)
    -- The source is the state of the call's observed checkpoint.
    (sourceOk : ((e.world n).state u).checkpointState
      after.currentEpochObservedJustifiedCheckpoint = .ok source)
    -- The walk from the start to the head passes `chain`, then the stored root.
    (walked : ((e.world n).state u).getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later))
    -- Each root of `chain`, and the stored root, is one-confirmed with the source.
    (confirmedAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ((e.world n).state u).isOneConfirmed config (optimistic n) head.root source
        (((e.world n).state u).tallyVotes source) member = .ok true)
    -- The call's assumed obligations hold, among them its realized guard and the window reserve.
    (obligations : CallObligations (e := e) 0 limit u optimistic n fcr after) :
    -- Every up-to-date honest store holds the stored root from the call to the limit.
    HonestHoldsFrom (e := e) after.confirmedRoot (e.world n).time limit ∨
      -- Or one of the five evidence alternatives holds.
      Bad (e := e) pre limit := by
  have rootMem : after.confirmedRoot ∈ chain ++ [after.confirmedRoot] := by simp
  have rootWalked : after.confirmedRoot ∈ chain ++ after.confirmedRoot :: later := by simp
  -- The root's realized post-state, from the call's realized guard.
  obtain ⟨-, realized, -, members⟩ :=
    obligations head slot start source chain later headOk slotOk selects sourceOk walked
  obtain ⟨block, rootState, blockFound, stateFound, recent⟩ := realized _ rootMem
  have blockOk := Store.block_ok_iff.mpr blockFound
  -- The call's time is the start of its slot.
  obtain ⟨callSlot, begin, callSlotOk, -, beginOk, timeEq⟩ := ctx.atSlots i n calls.1
  rw [slotOk, Except.ok.injEq] at callSlotOk
  subst callSlot
  -- The caller's store is reachable, with a forward clock.
  have forwardWith := e.forwardReachableWith
    (fun a ha => (ctx.start a ha) ▸ Store.ForwardReachableWith.anchor ctx.anchored) n u
    ctx.caller
  have reached := forwardWith.reachable
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq ctx.anchorSlot
  -- The balance source is on the chain of each walked member's parent.
  have onChainAll := sourceOnParentChain_of_walk ctx.toAnchorCtx ctx.sound
    ctx.slots ctx.positive ctx.long ctx.window ctx.roots ctx.absent
    ctx.caller ctx.anchorEpochBefore ctx.atSlots calls nBound headOk slotOk selects checked walked
  -- The root is above the start, and the call is at most one epoch after the start.
  obtain ⟨rootBlock, startBlock, rootBlockOk, startBlockOk, aboveStart⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots walked (by simp) rootWalked
  rw [blockOk, Except.ok.injEq] at rootBlockOk
  subst rootBlock
  obtain ⟨epoch, checkedSlot, rootEpoch, startEpoch, epochOk, checkedSlotOk, -, startEpochOk,
    epochLe, -⟩ := checked
  have epochEq : computeEpochAtSlot preset slot = epoch :=
    (Store.getCurrentStoreEpoch_eq slotOk epochOk).symm
  have startEpochEq : computeEpochAtSlot preset startBlock.slot = startEpoch := by
    simpa [Store.getBlockEpoch, startBlockOk, bind, Except.bind, pure, Except.pure] using
      startEpochOk
  subst epochEq startEpochEq
  have startRoot := epoch_le_of_slot_le (preset := preset) startBlock.slot block.slot
    (UInt64.lt_iff_toNat_lt.mp aboveStart).le
  have callNear : (computeEpochAtSlot preset slot).toNat ≤
      (computeEpochAtSlot preset block.slot).toNat + 1 := by
    omega
  have recency : (computeEpochAtSlot preset slot).toNat ≤
      rootState.currentJustifiedCheckpoint.epoch.toNat + 2 := by
    omega
  -- The terms of the root's one-confirmation.
  have confirmed := confirmedAll _ rootMem
  obtain ⟨support, threshold, supportOk, thresholdOk, -⟩ :=
    Store.exists_threshold_lt_of_isOneConfirmed confirmed
  obtain ⟨readSlot, readBlock, parent, boost, first, last, maximum, discount, adversary,
    readSlotOk, readBlockOk, parentOk, boostOk, firstOk, lastOk, maximumOk, discountOk,
    adversaryOk⟩ := Store.computeSafetyThreshold_eq_ok thresholdOk
  rw [slotOk, Except.ok.injEq] at readSlotOk
  subst readSlot
  rw [blockOk, Except.ok.injEq] at readBlockOk
  subst readBlock
  obtain ⟨beforeBlock, parentParticipants, -, beforeOk, parentParticipantsOk, -, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount blockOk parentOk
      firstOk discountOk
  -- The source window's reserve, at the reference store.
  obtain ⟨shift, -, -, reserveAll, -, -⟩ := members _ rootMem block parent first last
    beforeBlock boost maximum support discount adversary parentParticipants blockOk parentOk
    boostOk firstOk lastOk beforeOk maximumOk parentParticipantsOk supportOk discountOk
    adversaryOk
  obtain ⟨x, xJ, m, referenceSlot, finish, limitLe, xCurrent, referenceOk, finishOk⟩ :=
    ctx.reference
  have reserve := reserveAll x xJ m referenceSlot finish limitLe xCurrent referenceOk finishOk
  -- The reference store's last slot is no earlier than the call's.
  have lastLe : last ≤ finish := e.previousSlot_le_of_time_le ctx.start ctx.caller xJ
    (by omega) xCurrent slotOk referenceOk lastOk finishOk
  -- The range of the adversary and its committees.
  have lower := reached.parentsBelow anchorLe (ctx.absent u ctx.caller n nBound)
    after.confirmedRoot block parent blockFound (Store.block_ok_iff.mp parentOk)
  obtain ⟨startSlot, firstLe, startLe, startEpochLe, rangeOk⟩ :=
    Store.adversaryRange_start slotOk blockOk parentOk firstOk lastOk lower adversaryOk
  obtain ⟨weight, equivocation, -, equivocationOk⟩ :=
    Store.computeAdversarialWeight_eq_ok rangeOk
  obtain ⟨participants, participantsOk, -⟩ :=
    Store.exists_stake_equivocatorsOf_of_getEquivocationScore equivocationOk
  have byzantine : ByzantineStakeAtMost (fun v => balanceAt source v.toNat)
      (Store.activeMembers source participants) J
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 := by
    by_cases ordered : startSlot ≤ last
    · exact ⟨by norm_num, le_trans (Nat.le_add_right _ _)
        (reserve startSlot last participants firstLe ordered lastLe participantsOk)⟩
    · have empty : last < startSlot := by
        rw [UInt64.lt_iff_toNat_lt]
        rw [UInt64.le_iff_toNat_le] at ordered
        omega
      rw [Store.getCommitteesBetweenSlots_of_gt empty, Except.ok.injEq] at participantsOk
      subst participants
      have none : Store.activeMembers source ∅ = ∅ := by
        simp [Store.activeMembers]
      refine ⟨by norm_num, ?_⟩
      rw [none]
      simp [stake_empty]
  -- Lemmas 4 and 3: the honest supporters of the root carry positive stake.
  have descends : ((e.world n).state u).isAncestor ⟨head.root, .pending⟩
      ⟨after.confirmedRoot, .pending⟩ = .ok true :=
    (Store.parentRoot_of_getAncestorRoots walked blockOk).2.1
  have inside := forwardWith.supportersOf_mem_committees_of_near (balanceSource := source) anchorLe
    ctx.minLookahead (by have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := ctx.exitWindow; omega)
    (by have := ctx.ring; omega) slotOk blockOk startLe lastOk descends (by omega)
    participantsOk
  have noEquivocator : ∀ w ∈ J, ∀ v ∈ (e.start w).equivocatingIndices, v ∉ J := by
    intro w hw v member
    rw [ctx.start w hw, Store.getForkchoiceStore_equivocatingIndices ctx.anchored] at member
    simp at member
  have positive := e.lt_two_mul_honest_supportersOf_of_isOneConfirmed ctx.slots noEquivocator n
    ctx.caller (BeaconState.RegistryWithinLimit.indexable <| source_within ctx nBound sourceOk
      parentOk (onChainAll _ rootMem block parent blockOk parentOk).1) slotOk blockOk
    parentOk boostOk firstOk lastOk maximumOk discountOk adversaryOk rangeOk participantsOk
    confirmed inside (reached.checkpointState_aligned ctx.sound ctx.maxAligned sourceOk)
    ctx.increment byzantine
  obtain ⟨readSlot, readSlotOk, blocksLe, -⟩ :=
    forwardWith.forwardReachable.slots_le_current ctx.slots anchorLe
  rw [slotOk, Except.ok.injEq] at readSlotOk
  subst readSlot
  have discountLe := UInt64.le_iff_toNat_le.mp
    (Store.computeEmptySlotSupportDiscount_le blockOk parentOk firstOk lastOk maximumOk
      discountOk (blocksLe _ _ blockFound))
  obtain ⟨v, supporter, honest⟩ : ∃ v ∈ ((e.world n).state u).supportersOf source
      ⟨after.confirmedRoot, .pending⟩, v ∈ J := by
    by_contra absent
    have empty : {v ∈ ((e.world n).state u).supportersOf source
        ⟨after.confirmedRoot, .pending⟩ | v ∈ J} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v member
      exact absent ⟨v, (Finset.mem_filter.mp member).1, (Finset.mem_filter.mp member).2⟩
    rw [empty, stake_empty] at positive
    omega
  -- The supporter's vote is a sent honest statement before the call slot, for a descendant.
  have vote : ∃ v ∈ J, ∃ k, (e.world k).time ≤ (e.world n).time ∧ ∃ m ∈ (e.world k).sent,
      ∃ data, (v, data) ∈ statements config checks anchorState anchorBlock m ∧
        data.slot < slot ∧
        ((e.world n).state u).isAncestor ⟨data.beaconBlockRoot, .pending⟩
          ⟨after.confirmedRoot, .pending⟩ = .ok true := by
    obtain ⟨message, supported, latest, -, supportedOk, voteDescends⟩ :=
      ((e.world n).state u).exists_of_voteCountsFor
        (Store.voteCountsFor_of_mem_supportersOf supporter)
    obtain ⟨attestation, sentMessage, inView, messageEq, signed, origin⟩ :=
      e.exists_signed_origin_of_latestMessages ctx.anchored ctx.start ctx.caller latest
    subst messageEq
    rw [Store.isAncestor_getSupportedNode supportedOk] at voteDescends
    obtain ⟨readSlot, readSlotOk, past⟩ := origin.past
    rw [slotOk, Except.ok.injEq] at readSlotOk
    subst readSlot
    exact ⟨v, honest, n, le_rfl, sentMessage, e.view_subset_sent n u inView, attestation.data,
      signed, past, voteDescends⟩
  rcases Execution.rootHeld_of_honest_vote pre ctx.sync ctx.slots ctx.fits
      ctx.admitted ctx.prompt ctx.anchored ctx.sound ctx.anchorSlot
      ctx.anchorBoundary ctx.start ctx.bounded ctx.roots ctx.absent ctx.parameters ctx.genesis
      ctx.heldEarly ctx.enough ctx.terminal ctx.caller beginOk timeEq nBound blockFound
      stateFound recency vote with
    holds | collision | evidence
  · exact .inl holds
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inr (.inr (.inr evidence))))

/-- The block parent of a root in a store, or the root itself when the store lacks it. -/
private def parentOrSelf (store : Store preset fork) (r : Root) : Root :=
  match store.block r with
  | .ok b => b.parentRoot
  | .error _ => r

/-- The current target of a held head in a caller's store can be computed.

The only held block with an unknown parent is the anchor, before the call's epoch. -/
private theorem currentTarget_exists (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    {i n : ℕ} (event : events[i]? = some n) (bound : (e.world n).time ≤ limit) {head : Root}
    {headBlock : BeaconBlock preset fork}
    (headHeld : ((e.world n).state u).blocks[head]? = some headBlock) :
    ∃ target, ((e.world n).state u).getCurrentTarget config head = .ok target := by
  obtain ⟨slot, -, slotOk, slotEq, -, -⟩ := ctx.atSlots i n event
  have reached := (ctx.forward n).reachable
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq ctx.anchorSlot
  have lower := reached.parentsBelow anchorLe (ctx.absent u ctx.caller n bound)
  obtain ⟨_, -, anchorFound⟩ := reached.anchor_known
  have startOk := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot
  -- The anchor's slot is before the start of the call's epoch.
  have anchorBefore :
      anchorBlock.slot ≤ slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH := by
    have value := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have before := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at before value
    have later : firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
    have succ := Nat.lt_mul_div_succ anchorState.slot.toNat ctx.positive
    have grow := Nat.mul_le_mul_left preset.SLOTS_PER_EPOCH.toNat
      (show anchorState.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 ≤
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat by omega)
    rw [UInt64.le_iff_toNat_le, value, ctx.anchorSlot, Nat.mul_comm]
    omega
  obtain ⟨ancestor, walk⟩ := Store.getAncestor_ok_of_orphans_le lower
    (fun _ _ held orphan => UInt64.le_trans (reached.orphans_le anchorLe held orphan anchorFound)
      anchorBefore) (node := ⟨head, .pending⟩) headHeld
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  refine ⟨_, Store.getCurrentTarget_eq_ok_iff.mpr ⟨_, ancestor.root, epochOk, ?_, rfl⟩⟩
  simp [Store.getCheckpointBlock, startOk, walk, Except.mapError, bind, Except.bind, pure,
    Except.pure]

/-- In a walk from a head down to a start, each member's parent is the member before it.

The first member's parent is the start. -/
private theorem parentOrSelf_of_walk {store : Store preset fork} {head start : Root}
    {members later : List Root}
    (walked : store.getAncestorRoots head start = .ok (members ++ later)) :
    ∀ i (h : i < members.length), parentOrSelf store members[i] =
      if _ : i = 0 then start else members[i - 1]'(by omega) := by
  intro i h
  have inAll : i < (members ++ later).length := by simp; omega
  have get : (members ++ later)[i] = members[i] := List.getElem_append_left h
  obtain ⟨b, -, found, -, -⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots walked (by simp) (List.getElem_mem inAll)
  have split : store.getAncestorRoots head start = .ok ((members ++ later).take i ++
      (members ++ later)[i] :: (members ++ later).drop (i + 1)) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
    exact walked
  rw [← get, show parentOrSelf store (members ++ later)[i] = b.parentRoot by
    simp [parentOrSelf, found], (Store.parentRoot_of_getAncestorRoots split found).1]
  rcases i with _ | j
  · simp
  · have hj : j < members.length := by omega
    simp [List.getLast?_take, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

/-- The last root of a walk's prefix descends from every member of that prefix. -/
private theorem root_descends_of_walk {store : Store preset fork} {head start root m : Root}
    {chain later : List Root}
    (walked : store.getAncestorRoots head start = .ok (chain ++ root :: later))
    (mem : m ∈ chain ++ [root]) :
    store.isAncestor { root } { root := m } = .ok true := by
  obtain ⟨rootBlock, -, rootFound, -, -⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots (member := root) walked (by simp) (by simp)
  rcases List.mem_append.mp mem with inChain | isRoot
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem inChain
    have sub := Store.getAncestorRoots_of_append (older := s) (newer := t ++ root :: later)
      (by simpa using walked)
    exact (Store.parentRoot_of_getAncestorRoots (older := t) (newer := later) sub rootFound).2.2
  · rw [List.mem_singleton.mp isRoot]
    exact Store.isAncestor_self (Store.block_ok_iff.mp rootFound)

/-! ## Checkpoints justified before a call's epoch, or in it

A walk of the rule proves both source reads.

A call whose source is two epochs old walks only from a root above one that a call checked.

That check was in the epoch between them, so it fixes the justified checkpoint of that epoch.
-/

/-- With a source two epochs old, a recent start is the root stored by the call before.

It is not the anchor's root. -/
private theorem start_eq_stored_of_lag
    {anchor : Store preset fork} {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    {limit : ℕ}
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is by the limit.
    (bound : (e.world n).time ≤ limit)
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {startEpoch : Epoch}
    -- The caller's store computes the head.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The call selects the start.
    (selects : ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot
      head.root slot start)
    -- The start is of the epoch `startEpoch`.
    (startOk : ((e.world n).state u).getBlockEpoch start = .ok startEpoch)
    -- That is the epoch before the call's or a later one.
    (recent : (computeEpochAtSlot preset slot).toNat ≤ startEpoch.toNat + 1)
    -- The observed checkpoint is two epochs before the call's epoch.
    (lag : after.currentEpochObservedJustifiedCheckpoint.epoch.toNat + 2 =
      (computeEpochAtSlot preset slot).toNat) :
    -- The start is the root that the call reads.
    start = fcr.confirmedRoot ∧
      -- It is not the anchor's root.
      start ≠ anchor.finalizedCheckpoint.root := by
  have forward := ctx.forward n
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
  obtain ⟨-, firstObserved, startRec⟩ := start_recent ctx calls bound
    (fun j _ m fcr' c b => facts ctx j m fcr' fcr c b)
  obtain ⟨slotN, slotNOk, slotNNat, -⟩ := call_slot ctx calls.1
  have sameSlot : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  subst slotN
  have hE : (computeEpochAtSlot preset slot).toNat =
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div, slotNNat]
  -- The anchor's root is recent only in the run's first epoch, where the source is not that old.
  have notAnchor : start ≠ anchor.finalizedCheckpoint.root := by
    intro isAnchor
    rw [isAnchor, anchorRun.finalizedCheckpointOk] at startOk
    have startIs : startEpoch = getCurrentEpoch anchorState :=
      anchor_epoch forward.reachable ctx.anchorSlot anchorRun.anchorRootOk startOk
    rw [startIs] at recent
    have before := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
    have hF : (computeEpochAtSlot preset firstSlot).toNat =
        firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp [computeEpochAtSlot, UInt64.toNat_div]
    have low : (computeEpochAtSlot preset firstSlot).toNat ≤
        (computeEpochAtSlot preset slot).toNat := by
      rw [hE, hF]
      exact Nat.div_le_div_right (Nat.le_add_right _ _)
    have observed := firstObserved (by rw [← hE, ← hF]; omega)
    rw [observed, anchorRun.finalizedCheckpointOk] at lag
    dsimp only at lag
    omega
  rcases selects.eq_or with ⟨kept, -, -⟩ | finalized | ⟨observed, -, -, -⟩
  · exact ⟨kept, notAnchor⟩
  · -- Another finalized root is at least two epochs old, so it is not recent.
    exfalso
    have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset slot) := by
      simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
    by_cases same : ((e.world n).state u).finalizedCheckpoint = anchor.finalizedCheckpoint
    · exact notAnchor (by rw [finalized, same])
    · obtain ⟨rootEpoch, rootOk, below, lagged⟩ := forward.finalized_epoch_add_two_le
        ctx.anchored ctx.sound (UInt64.le_of_eq ctx.anchorSlot) ctx.slots ctx.positive ctx.window
        (anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots ctx.caller bound) same epochOk
      rw [finalized] at startOk
      have sameEpoch : rootEpoch = startEpoch := Except.ok.inj (rootOk.symm.trans startOk)
      subst rootEpoch
      omega
  · -- The observed block is no later than its checkpoint's epoch, so it is not recent either.
    exfalso
    obtain ⟨-, -, read⟩ := startRec head slot start headOk slotOk selects startEpoch startOk
      (by rw [← hE]; exact recent)
    obtain ⟨block, held, below, -⟩ := Store.getCheckpointBlock_self ctx.positive read
    rw [observed] at startOk
    obtain ⟨startBlock, startHeld, epochIs⟩ := found_of_blockEpoch startOk
    have sameBlock : startBlock = block := Option.some.inj (startHeld.symm.trans held)
    subst startBlock
    rw [epochIs] at below
    omega

/-- With a source two epochs old, a recent start is above a root checked in the epoch between.

The proof goes back through the calls of the epoch to the last call of the epoch before. -/
private theorem checkedRoot_of_lag
    {Δ : ℕ} {anchor : Store preset fork} {limit : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot) :
    -- Call `i` of the caller is at event `n`, by the limit.
    ∀ (i n : ℕ) (fcr after : FastConfirmationStore),
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      (e.world n).time ≤ limit →
      -- The root that each earlier call stores satisfies the call invariant at that call.
      (∀ i' < i, ∀ n' fcr' after',
        CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i' n' fcr' after' →
        CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n'
          after'.confirmedRoot) →
      -- The call selects a start of the epoch before its own or of a later one.
      ∀ (head : ForkChoiceNode) (slot : Slot) (start : Root) (startEpoch : Epoch),
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot head.root
        slot start →
      ((e.world n).state u).getBlockEpoch start = .ok startEpoch →
      (computeEpochAtSlot preset slot).toNat ≤ startEpoch.toNat + 1 →
      -- The observed checkpoint is two epochs before the call's epoch.
      after.currentEpochObservedJustifiedCheckpoint.epoch.toNat + 2 =
        (computeEpochAtSlot preset slot).toNat →
      -- Then the start descends from a root of the epoch before the call's.
      ∃ (epoch : Epoch) (root : Root),
        epoch.toNat + 1 = (computeEpochAtSlot preset slot).toNat ∧
        getCurrentEpoch anchorState < epoch ∧
        -- One of the caller's calls of that epoch checked its target.
        TargetChecked (e := e) 0 anchor.finalizedCheckpoint.root u n epoch root
          (limit + 1) ∧
        ((e.world n).state u).isAncestor { root := start } { root } = .ok true := by
  intro i
  induction i with
  | zero =>
    -- The first call reads the anchor's root.
    intro n fcr after calls bound _ head slot start startEpoch headOk slotOk selects startOk recent
      lag
    obtain ⟨kept, notAnchor⟩ := start_eq_stored_of_lag ctx.toCallsCtx calls bound headOk slotOk
      selects startOk recent lag
    obtain ⟨rfl, -⟩ := call_zero ctx.long calls
    exact absurd kept notAnchor
  | succ j ih =>
    intro n fcr after calls bound earlier head slot start startEpoch headOk slotOk selects startOk
      recent lag
    obtain ⟨kept, -⟩ := start_eq_stored_of_lag ctx.toCallsCtx calls bound headOk slotOk selects
      startOk recent lag
    subst kept
    obtain ⟨m, fcr', prevCall, mn, -, slotN, slotNOk, slotNNat, observed⟩ :=
      call_succ ctx.toCallsCtx calls
    have sameSlot : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
    subst slotN
    have mBound : (e.world m).time ≤ limit := (e.monotone_time mn.le).trans bound
    obtain ⟨slotM, slotMOk, slotMNat, -⟩ := call_slot ctx.toCallsCtx prevCall.1
    have epochMOk : ((e.world m).state u).getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset slotM) := by
      simp [Store.getCurrentStoreEpoch, slotMOk, bind, Except.bind, pure, Except.pure]
    -- The stored root has the same epoch in the store of the call before.
    obtain ⟨rootEpoch, rootOk⟩ := root_known (ctx.forward m).reachable ctx.sound ctx.anchorSlot
      ctx.positive ctx.window
      (anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots ctx.caller mBound) prevCall.2.2
    have sameRoot : rootEpoch = startEpoch :=
      Except.ok.inj ((e.getBlockEpoch_of_le mn.le rootOk).symm.trans startOk)
    subst rootEpoch
    have hN : (computeEpochAtSlot preset slot).toNat =
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp [computeEpochAtSlot, UInt64.toNat_div]
    have hM : (computeEpochAtSlot preset slotM).toNat =
        slotM.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp [computeEpochAtSlot, UInt64.toNat_div]
    have nextSlot : slot.toNat = slotM.toNat + 1 := by omega
    -- What the call before had checked is still checked in the later store.
    have lift : ∀ epoch root,
        TargetChecked (e := e) 0 anchor.finalizedCheckpoint.root u m epoch root
          (limit + 1) →
        TargetChecked (e := e) 0 anchor.finalizedCheckpoint.root u n epoch root
          (limit + 1) := by
      rintro epoch root ⟨k, kLe, origin, rootRead, originRead, below, checked, covers⟩
      exact ⟨k, kLe.trans mn.le, origin, e.getBlockEpoch_of_le mn.le rootRead,
        e.getBlockEpoch_of_le mn.le originRead, e.isAncestor_of_le mn.le below, checked, covers⟩
    rcases observed with ⟨boundary, -⟩ | ⟨inside, observed⟩
    · -- At the epoch's first slot, the call before is in the epoch between and stored the root.
      have onBoundary := boundary
      rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq] at onBoundary
      have less : slotM.toNat / preset.SLOTS_PER_EPOCH.toNat <
          slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
        rw [Nat.div_lt_iff_lt_mul ctx.positive,
          Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero onBoundary)]
        omega
      obtain ⟨rootBlock, rootFound, rootIs⟩ := found_of_blockEpoch rootOk
      have stored := (ctx.forward m).block_epoch_le_current ctx.slots
        (UInt64.le_of_eq ctx.anchorSlot) slotMOk rootFound
      rw [rootIs] at stored
      have step : (computeEpochAtSlot preset slotM).toNat + 1 =
          (computeEpochAtSlot preset slot).toNat := by omega
      have sameEpoch : startEpoch = computeEpochAtSlot preset slotM :=
        UInt64.toNat_inj.mp (by omega)
      have checked := (earlier j (Nat.lt_succ_self j) m fcr' fcr prevCall).2.2 _ epochMOk
        (by rw [← sameEpoch]; exact rootOk)
      obtain ⟨_, held, -⟩ := found_of_blockEpoch startOk
      exact ⟨_, fcr.confirmedRoot, step, anchorStateEpoch_lt_call ctx prevCall.1 slotMOk,
        lift _ _ checked, Store.isAncestor_self held⟩
    · -- Inside the epoch, the call before is in it too and had a recent start with that source.
      have offBoundary := inside
      rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not] at offBoundary
      have sameEpoch : (computeEpochAtSlot preset slot).toNat =
          (computeEpochAtSlot preset slotM).toNat := by
        rw [hN, hM, nextSlot, Nat.succ_div, ite_eq_right, Nat.add_zero]
        intro divides
        rw [nextSlot] at offBoundary
        exact offBoundary (Nat.dvd_iff_mod_eq_zero.mp divides)
      rw [observed] at lag
      have earlierM : ∀ i' < j, ∀ n' fcr' after',
          CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i' n' fcr'
            after' →
          CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n'
            after'.confirmedRoot := fun i' lt => earlier i' (Nat.lt_succ_of_lt lt)
      obtain ⟨headM, slotM', startM, headMOk, slotMOk', selectsM, result⟩ :=
        Store.onFastConfirmation_checked prevCall.2.2
      have sameSlotM : slotM' = slotM := Except.ok.inj (slotMOk'.symm.trans slotMOk)
      subst slotM'
      rcases result with same | ⟨-, checked, _, chain, later, -, walked, -⟩
      · -- Without a walk, it stored its start.
        obtain ⟨epoch, root, step, afterAnchor, rootChecked, below⟩ := ih m fcr' fcr prevCall
          mBound earlierM headM slotM startM startEpoch headMOk slotMOk selectsM
          (by rw [← same]; exact rootOk) (by omega) (by omega)
        exact ⟨epoch, root, by omega, afterAnchor, lift _ _ rootChecked,
          by rw [same]; exact e.isAncestor_of_le mn.le below⟩
      · -- With a walk, its start was recent and the stored root descends from it.
        obtain ⟨epochM, _, _, startMEpoch, epochMOk', -, -, startMOk, recentM, -⟩ := checked
        have sameEpochM : epochM = computeEpochAtSlot preset slotM :=
          Except.ok.inj (epochMOk'.symm.trans epochMOk)
        subst epochM
        obtain ⟨epoch, root, step, afterAnchor, rootChecked, below⟩ := ih m fcr' fcr prevCall
          mBound earlierM headM slotM startM startMEpoch headMOk slotMOk selectsM startMOk recentM
          (by omega)
        have above := Store.isAncestor_terminal_of_getAncestorRoots walked
          (by simp : fcr.confirmedRoot ∈ chain ++ fcr.confirmedRoot :: later)
        obtain ⟨_, startHeld, -⟩ := found_of_blockEpoch startMOk
        obtain ⟨_, rootHeld⟩ := Store.held_of_isAncestor below
        exact ⟨epoch, root, by omega, afterAnchor, lift _ _ rootChecked,
          e.isAncestor_of_le mn.le (Store.isAncestor_trans startHeld rootHeld above below)⟩

/-- An up-to-date honest receiver's justified checkpoint of a call's epoch has an honest voter.

The call is at the epoch's first slot.

The duty is at or after the call and before the receiver's event. -/
theorem signer_of_first_slot
    {Δ : ℕ} {anchor : Store preset fork} {limit : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    {i n : ℕ} {slot : Slot}
    -- The call of index `i` is at event `n`.
    (event : events[i]? = some n)
    -- The caller reads the current slot `slot` there.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- That slot starts an epoch.
    (boundary : isStartSlotAtEpoch preset slot = .ok true)
    {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ}
    -- Its event `k` is by the limit.
    (kBound : (e.world k).time ≤ limit)
    -- The receiver is up to date.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- Its justified checkpoint is of that epoch.
    (sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch =
      computeEpochAtSlot preset slot) :
    -- An honest `v` has a duty at event `j` whose vote has that checkpoint as its target.
    ∃ v ∈ J, ∃ j data,
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        (e.world j).time ((e.world j).view v) ((e.world j).state v) data ∧
      data.target = ((e.world k).state w).justifiedCheckpoint ∧
      -- The duty is at or after the call and before the receiver's event.
      (e.world n).time ≤ (e.world j).time ∧ (e.world j).time < (e.world k).time := by
  obtain ⟨slot', begin, slotOk', -, beginOk, atSlot⟩ := ctx.atSlots i n event
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  have startOk := computeStartSlotAtEpoch_of_isStartSlotAtEpoch ctx.positive boundary
  obtain ⟨current, currentOk, -, -⟩ := (e.forwardReachable
    (fun a ha => (ctx.start a ha) ▸ Store.ForwardReachable.anchor ctx.anchored) k w
    receiver).slots_le_current ctx.slots (UInt64.le_of_eq ctx.anchorSlot)
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
  -- An honest validator signed the checkpoint, in its epoch, so at or after the call.
  obtain ⟨v, honest, _, -, _, sent, data, signed, target, before⟩ := ctx.signedAll w receiver k
    current (Nat.zero_le _) kBound ready currentOk (by
      rw [sameEpoch, ← ctx.anchorEpochOk, anchorRun.justifiedCheckpointOk]
      exact anchorStateEpoch_lt_call ctx event slotOk)
  obtain ⟨j, -, duty⟩ := e.exists_maySign_of_signed sent signed honest
  obtain ⟨low, high⟩ := duty_window_of_slot_le ctx.start ctx.fits beginOk receiver ready currentOk
    honest duty (boundary_le_of_duty duty (by rw [target, sameEpoch]; exact startOk)) before
  exact ⟨v, honest, j, data, duty, target, atSlot.le.trans low, high⟩

/-- A checkpoint read on a chain that reads the source reads the source too, in each honest store.

The chain is in one honest store, and the other holds the checkpoint's block. -/
private theorem sourceRead_of_checkpointRead
    {anchor : Store preset fork} {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    {limit : ℕ}
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- The facts that the walk reads hold up to the limit.
    {horizon : Epoch} (good : Good (e := e) horizon limit)
    -- Both validators are honest.
    {a w : ValidatorIndex} (holder : a ∈ J) (receiver : w ∈ J) {j k : ℕ}
    -- Both events are by the limit.
    (jBound : (e.world j).time ≤ limit) (kBound : (e.world k).time ≤ limit)
    {tip justified : Root} {checkpoint : Checkpoint} {epoch : Epoch}
    -- The source's epoch is before the checkpoint's.
    (later : checkpoint.epoch < epoch)
    -- The chain of `tip` has the checkpoint's block at its epoch.
    (tipRead : ((e.world j).state a).getCheckpointBlock tip epoch = .ok justified)
    -- It has the source's block at the source's epoch.
    (sourceRead : ((e.world j).state a).getCheckpointBlock tip checkpoint.epoch =
      .ok checkpoint.root)
    {justifiedBlock : BeaconBlock preset fork}
    -- The receiver holds the checkpoint's block.
    (held : ((e.world k).state w).blocks[justified]? = some justifiedBlock) :
    -- The checkpoint's chain reads the source's block at the source's epoch.
    ((e.world k).state w).getCheckpointBlock justified checkpoint.epoch = .ok checkpoint.root := by
  have reached := fun i b (hb : b ∈ J) =>
    e.reachable (fun c hc => (ctx.start c hc) ▸ Store.Reachable.anchor ctx.anchored) i b hb
  rw [Store.getCheckpointBlock_trans tipRead (UInt64.le_of_lt later)] at sourceRead
  obtain ⟨boundary, sourceBlock, boundaryOk, sourceHeld, sourceLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock sourceRead
  exact Store.getCheckpointBlock_of_same_blocks (reached k w receiver)
    (good.blocks a holder w receiver j k jBound kBound) boundaryOk
    (UInt64.le_trans ((reached j a holder).anchorSlot_le (UInt64.le_of_eq ctx.anchorSlot)
      sourceHeld) sourceLe) ⟨justifiedBlock, held⟩ sourceRead

/-- A justified checkpoint reads the source if an honest vote for it is in the parent's coverage. -/
private theorem sourceRead_of_signer
    {Δ : ℕ} {anchor : Store preset fork} {limit : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads hold up to the limit.
    (good : Good (e := e) horizon limit)
    {n : ℕ}
    -- The call is by the limit.
    (nBound : (e.world n).time ≤ limit)
    {parentRoot : Root} {parent : BeaconBlock preset fork} {checkpoint : Checkpoint}
    -- The source checkpoint is on the parent's chain in the caller's store.
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    -- The caller holds the parent.
    (callerParent : ((e.world n).state u).blocks[parentRoot]? = some parent)
    {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ}
    -- Its event `k` is by the limit.
    (kBound : (e.world k).time ≤ limit)
    -- Up-to-date honest heads descend from the parent from the call until the receiver's event.
    (parentCovers : HonestHeadsCover (e := e) parentRoot (e.world n).time (e.world k).time)
    -- The receiver's justified epoch is after the source's.
    (later : checkpoint.epoch < ((e.world k).state w).justifiedCheckpoint.epoch)
    {v : ValidatorIndex}
    -- The signer `v` is honest.
    (honest : v ∈ J) {j : ℕ} {data : AttestationData}
    -- At event `j`, it may sign the vote `data`.
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      (e.world j).time ((e.world j).view v) ((e.world j).state v) data)
    -- The vote's target is the receiver's justified checkpoint.
    (target : data.target = ((e.world k).state w).justifiedCheckpoint)
    -- The duty is at or after the call.
    (low : (e.world n).time ≤ (e.world j).time)
    -- It is before the receiver's event.
    (high : (e.world j).time < (e.world k).time) :
    -- The justified block's chain reads the source's block at the source's epoch.
    ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
      checkpoint.epoch = .ok checkpoint.root := by
  have reached := fun i a (ha : a ∈ J) =>
    e.reachable (fun b hb => (ctx.start b hb) ▸ Store.Reachable.anchor ctx.anchored) i a ha
  have jBound : (e.world j).time ≤ limit := by omega
  obtain ⟨justifiedBlock, justifiedKnown⟩ := (reached k w receiver).checkpoint_held ctx.sound
    (UInt64.le_of_eq ctx.anchorSlot) ctx.positive ctx.window
    (Execution.anchor_stateRoot_nonzero ctx.anchored ctx.start ctx.roots receiver kBound)
    (checkpoint := ((e.world k).state w).justifiedCheckpoint) (by simp)
  -- The signer's head descends from the parent, and reads the checkpoint at its epoch.
  obtain ⟨signerHead, above, signerRead⟩ := signerHead_of_duty ctx.anchored ctx.start
    ctx.anchorSlot ctx.anchorBoundary ctx.roots parentCovers honest receiver (k := k) duty low high
    jBound (checkpointBlock := justifiedBlock) (by rw [target]; exact justifiedKnown)
  obtain ⟨signerParent, signerParentHeld⟩ := Store.held_of_isAncestor above
  have same := good.blocks u ctx.caller v honest n j nBound jBound _ _ _ callerParent
    signerParentHeld
  subst same
  -- That head reads the source through the parent, so the checkpoint does too.
  have sourceRead := (Execution.getCheckpointBlock_of_aboveParent ctx.anchored ctx.start
    ctx.anchorSlot ctx.positive ctx.caller honest nBound jBound onChain signerParentHeld
    (.inl above)).resolve_right (e.not_honestCollision_of_agree good.blocks)
  rw [target] at signerRead
  exact sourceRead_of_checkpointRead ctx.toCallsCtx good honest receiver jBound kBound later
    signerRead sourceRead justifiedKnown

/-- The current-target test passes only with a no-conflict test that passes. -/
private theorem noConflict_of_currentTarget
    -- The increment of effective balances is positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) {store : Store preset fork}
    {head : Root}
    -- The current-target test for the head passes.
    (check : store.willCurrentTargetBeJustified config head = .ok true) :
    store.willNoConflictingCheckpointBeJustified config head = .ok true :=
  Store.willNoConflictingCheckpointBeJustified_of_willCurrentTargetBeJustified
    (fun zero => by rw [zero] at positive; exact absurd positive (by decide)) check

/-- A checked root's chain holds each up-to-date honest justified checkpoint of its epoch.

The pin of the checking call names an honest signer of that checkpoint.

A signer that voted by the check voted for the checked target: it votes once in an epoch.

Otherwise it voted after the check, from a head above the checked origin. -/
private theorem justified_of_targetChecked
    {Δ : ℕ} {anchor : Store preset fork} {limit : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads hold up to the limit.
    (good : Good (e := e) horizon limit)
    {n : ℕ}
    -- The caller's event `n` is by the limit.
    (nBound : (e.world n).time ≤ limit)
    {epoch : Epoch} {root : Root}
    -- One of the caller's calls checked the target of the root's epoch, covered to the limit.
    (checked : TargetChecked (e := e) 0 anchor.finalizedCheckpoint.root u n epoch root
      (limit + 1))
    -- That epoch is after the anchor's.
    (afterAnchor : getCurrentEpoch anchorState < epoch)
    {w : ValidatorIndex}
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ}
    -- Its event `k` is by the limit.
    (kBound : (e.world k).time ≤ limit)
    -- The receiver is up to date.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- Its justified checkpoint is of that epoch.
    (sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch = epoch) :
    -- The root's chain has the justified block as its checkpoint block of that epoch.
    ((e.world n).state u).getCheckpointBlock root epoch =
      .ok ((e.world k).state w).justifiedCheckpoint.root := by
  obtain ⟨m, mLe, origin, -, originOk, below, checkedOrigin, covers⟩ := checked
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
  rcases checkedOrigin with rfl | ⟨headM, -, epochOkM, headOkM, checkM, aboveM, reservedM,
    slotM, beginM, slotOkM, beginOkM, atSlotM⟩
  · -- The anchor's block is of an epoch before this one, so it is not the origin.
    rw [anchorRun.finalizedCheckpointOk] at originOk
    have same : epoch = getCurrentEpoch anchorState :=
      anchor_epoch (ctx.forward n).reachable ctx.anchorSlot anchorRun.anchorRootOk originOk
    rw [same] at afterAnchor
    exact absurd afterAnchor (UInt64.lt_irrefl _)
  have mBound : (e.world m).time ≤ limit := (e.monotone_time mLe).trans nBound
  have reached := fun l a (ha : a ∈ J) =>
    e.reachable (fun b hb => (ctx.start b hb) ▸ Store.Reachable.anchor ctx.anchored) l a ha
  obtain ⟨originBlock, originHeld, originEpoch⟩ := found_of_blockEpoch originOk
  -- A block above the origin has the origin's checkpoint of the epoch, and so has the root.
  have meets : ∀ a ∈ J, ∀ l, (e.world l).time ≤ limit → ∀ x,
      ((e.world l).state a).isAncestor { root := x } { root := origin } = .ok true →
      ((e.world l).state a).getCheckpointBlock x epoch =
        .ok ((e.world k).state w).justifiedCheckpoint.root →
      ((e.world n).state u).getCheckpointBlock root epoch =
        .ok ((e.world k).state w).justifiedCheckpoint.root := by
    intro a ha l lBound x xAbove xRead
    obtain ⟨heldBlock, held⟩ := Store.held_of_isAncestor xAbove
    have same : heldBlock = originBlock :=
      good.blocks a ha u ctx.caller l n lBound nBound _ _ _ held originHeld
    subst heldBlock
    exact Store.getCheckpointBlock_of_shared_origin (reached l a ha) (reached n u ctx.caller)
      ctx.anchorSlot (good.blocks a ha u ctx.caller l n lBound nBound) xRead held xAbove
      originEpoch below
  have check := noConflict_of_currentTarget ctx.incrementPositive checkM
  obtain ⟨targetM, targetOkM, -⟩ := bind_ok_iff.mp check
  have targetEpochM := Store.epoch_eq_of_getCurrentTarget epochOkM targetOkM
  rcases Execution.target_or_later_duty_of_noConflictingCheckpoint ctx.anchored ctx.start
      ctx.anchorSlot ctx.sound ctx.fits ctx.windows ctx.parameters ctx.roots ctx.bounded good.blocks
      good.agree (by rw [ctx.anchorEpochOk]; exact ctx.pinned) ctx.caller receiver headOkM check
      targetOkM reservedM
      (by rw [targetEpochM, anchorRun.justifiedCheckpointOk]; exact afterAnchor) slotOkM beginOkM
      atSlotM mBound kBound ready (sameEpoch.trans targetEpochM.symm) with
    eq | ⟨v, honest, j, data, duty, dataTarget, low, high⟩
  · -- That call's target is read from its head, above the origin.
    have readM : ((e.world m).state u).getCheckpointBlock headM.root targetM.epoch =
        .ok targetM.root := by
      obtain ⟨_, _, -, readM, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOkM
      exact readM
    exact meets u ctx.caller m mBound headM.root aboveM (by rw [eq, ← targetEpochM]; exact readM)
  · -- A later signer's head is above the origin, by the origin's coverage from that call.
    have jBound : (e.world j).time ≤ limit := by omega
    obtain ⟨justifiedBlock, justifiedKnown⟩ := (reached k w receiver).checkpoint_held ctx.sound
      (UInt64.le_of_eq ctx.anchorSlot) ctx.positive ctx.window
      (Execution.anchor_stateRoot_nonzero ctx.anchored ctx.start ctx.roots receiver kBound)
      (checkpoint := ((e.world k).state w).justifiedCheckpoint) (by simp)
    obtain ⟨signerHead, signerAbove, signerRead⟩ := signerHead_of_duty ctx.anchored ctx.start
      ctx.anchorSlot ctx.anchorBoundary ctx.roots covers honest receiver (k := k) duty low
      (by omega) jBound (checkpointBlock := justifiedBlock)
      (by rw [dataTarget]; exact justifiedKnown)
    exact meets v honest j jBound signerHead signerAbove
      (by rw [← sameEpoch, ← dataTarget]; exact signerRead)

/-- In a walk, each justified checkpoint between the source's epoch and the call's reads the source.

There is one such epoch, and only when the source is two epochs before the call. -/
private theorem earlyEpochReads_of_walk
    {Δ : ℕ} {anchor : Store preset fork} {limit : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads hold up to the limit.
    (good : Good (e := e) horizon limit)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (nBound : (e.world n).time ≤ limit)
    -- The root that each earlier call stores satisfies the call invariant at that call.
    (earlier : ∀ i' < i, ∀ n' fcr' after',
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i' n' fcr' after' →
      CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n'
        after'.confirmedRoot)
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {chain later : List Root}
    -- The caller's store computes the head.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The call selects the start.
    (selects : ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot
      head.root slot start)
    -- The stored root passes the checkpoint tests of the walk from the start.
    (checked : ((e.world n).state u).FastConfirmationChecked config after head.root start
      after.confirmedRoot)
    -- The observed checkpoint is on each walked parent's chain, in its epoch or the two before.
    (onChainAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ∀ (block parent : BeaconBlock preset fork),
      ((e.world n).state u).block member = .ok block →
      ((e.world n).state u).block block.parentRoot = .ok parent →
      SourceOnParentChain ((e.world n).state u) after.currentEpochObservedJustifiedCheckpoint
        block.parentRoot parent)
    -- The walk from the start to the head passes `chain`, then the stored root.
    (walked : ((e.world n).state u).getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later)) :
    -- Each walked member's parent has the read for the epochs before the call's.
    EarlyEpochReads (e := e) u n head.root (chain ++ [after.confirmedRoot])
      after.currentEpochObservedJustifiedCheckpoint limit := by
  intro member mem block parent target blockOk parentOk targetOk w receiver k receiverHead _ _
    kBound ready receiverHeadOk _ _ _ _ afterSource beforeTarget
  left
  obtain ⟨callEpoch, _, _, startEpoch, epochOk, -, -, startOk, recent, -⟩ := checked
  have callEpochIs := Store.getCurrentStoreEpoch_eq slotOk epochOk
  have targetEpoch := Store.epoch_eq_of_getCurrentTarget epochOk targetOk
  rw [callEpochIs] at recent targetEpoch
  -- The source is at most two epochs before the call, so here it is exactly two.
  obtain ⟨-, -, startRec⟩ := start_recent ctx.toCallsCtx calls nBound
    (fun j _ m fcr' c b => facts ctx.toCallsCtx j m fcr' fcr c b)
  obtain ⟨slotN, slotNOk, slotNNat, -⟩ := call_slot ctx.toCallsCtx calls.1
  have sameSlot : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  subst slotN
  have hE : (computeEpochAtSlot preset slot).toNat =
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div, slotNNat]
  obtain ⟨-, twoBefore, -⟩ := startRec head slot start headOk slotOk selects startEpoch startOk
    (by rw [← hE]; exact recent)
  rw [← hE] at twoBefore
  have low := UInt64.lt_iff_toNat_lt.mp afterSource
  have high := UInt64.lt_iff_toNat_lt.mp beforeTarget
  rw [targetEpoch] at high
  -- So the start is above a root that an earlier call checked in the epoch between.
  obtain ⟨epoch, root, step, afterAnchor, rootChecked, below⟩ := checkedRoot_of_lag ctx
    i n fcr after calls nBound earlier head slot start startEpoch headOk slotOk selects startOk
    recent (by omega)
  have sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch = epoch :=
    UInt64.toNat_inj.mp (by omega)
  obtain ⟨justifiedBlock, justifiedHeld⟩ :=
    Store.held_of_isAncestor (Store.isAncestor_getHead receiverHeadOk)
  have rootRead := justified_of_targetChecked ctx good nBound rootChecked afterAnchor
    receiver kBound ready sameEpoch
  -- The parent is above the start, so it reads the same checkpoint, and it reads the source.
  obtain ⟨_, _, _, rootOk, -⟩ := rootChecked
  obtain ⟨rootBlock, rootHeld, rootEpochIs⟩ := found_of_blockEpoch rootOk
  obtain ⟨_, startHeld, -⟩ := found_of_blockEpoch startOk
  have parentAbove := Store.isAncestor_trans startHeld rootHeld
    (parent_above (members := chain ++ [after.confirmedRoot]) (later := later) startHeld
      (by simpa using walked) mem blockOk) below
  have parentRead := Store.getCheckpointBlock_of_ancestor_epoch rootHeld parentAbove
    (le_of_eq (by rw [rootEpochIs])) rootRead
  exact sourceRead_of_checkpointRead ctx.toCallsCtx good ctx.caller receiver nBound kBound
    (by rw [← sameEpoch]; exact afterSource) parentRead
    (onChainAll member mem block parent blockOk parentOk).2.2 justifiedHeld

/-- In a walk, the other justified checkpoints of the call's epoch read the call's source. -/
private theorem callEpochReads_of_walk [DecidablePred (· ∈ J)]
    {Δ : ℕ} {anchor : Store preset fork} {limit : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads hold up to the limit.
    (good : Good (e := e) horizon limit)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (nBound : (e.world n).time ≤ limit)
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {chain later : List Root}
    -- The caller's store computes the head.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The call has the checkpoint inputs for the stored root from the start.
    (inputs : CallCheckpointInputs (e := e) 0 anchor.finalizedCheckpoint.root u n after head
      start after.confirmedRoot)
    -- The start has the call invariant, with no margin.
    (startInv : CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n start)
    -- Up-to-date honest heads descend from the start from the call to the limit.
    (startCovers : HonestHeadsCover (e := e) start (e.world n).time (limit + 1))
    -- The observed checkpoint is on each walked parent's chain, in its epoch or the two before.
    (onChainAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ∀ (block parent : BeaconBlock preset fork),
      ((e.world n).state u).block member = .ok block →
      ((e.world n).state u).block block.parentRoot = .ok parent →
      SourceOnParentChain ((e.world n).state u) after.currentEpochObservedJustifiedCheckpoint
        block.parentRoot parent)
    -- The walk from the start to the head passes `chain`, then the stored root.
    (walked : ((e.world n).state u).getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later)) :
    -- Each walked member's parent has the call-epoch read.
    CallEpochReads (e := e) u n head.root (chain ++ [after.confirmedRoot])
      after.currentEpochObservedJustifiedCheckpoint limit := by
  intro T _ high coversAll member mem block parent target blockOk parentOk targetOk w receiver k
    _ _ _ kHigh ready _ _ _ _ _ after' sameTarget other
  left
  have kBound : (e.world k).time ≤ limit := kHigh.trans high
  have onChain := onChainAll member mem block parent blockOk parentOk
  have callerParent := Store.block_ok_iff.mp parentOk
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have targetEpoch := Store.epoch_eq_of_getCurrentTarget epochOk targetOk
  have sameEpoch := sameTarget.trans targetEpoch
  -- The parent is the start or an earlier member, so it is covered until the receiver's event.
  have parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time
      (e.world k).time := by
    obtain ⟨index, inRange, rfl⟩ := List.getElem_of_mem mem
    have parentIs := parentOrSelf_of_walk (members := chain ++ [after.confirmedRoot])
      (later := later) (by simpa using walked) index inRange
    rw [show parentOrSelf ((e.world n).state u) (chain ++ [after.confirmedRoot])[index] =
      block.parentRoot by simp [parentOrSelf, blockOk]] at parentIs
    rw [parentIs]
    split
    · exact honestHeadsCover_mono startCovers le_rfl (by omega)
    · exact honestHeadsCover_mono (coversAll _ (List.getElem_mem _)) le_rfl kHigh
  by_cases boundary : isStartSlotAtEpoch preset slot = .ok true
  · -- At the epoch's first slot, a signer of the checkpoint votes at or after the call.
    obtain ⟨v, honest, j, data, duty, dataTarget, low, before⟩ :=
      signer_of_first_slot ctx calls.1 slotOk boundary receiver kBound ready sameEpoch
    exact sourceRead_of_signer ctx good nBound onChain callerParent receiver kBound parentCovers
      after' honest duty dataTarget low before
  have offStart : isStartSlotAtEpoch preset slot = .ok false := by
    rw [isStartSlotAtEpoch_eq] at boundary ⊢
    simpa using boundary
  obtain ⟨checked, descends, reserved, -, -, epochs⟩ := inputs
  obtain ⟨epoch', slot', rootEpoch, startEpoch, epochOk', slotOk', rootOk, startOk, -, tests⟩ :=
    checked
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  obtain rfl := Except.ok.inj (epochOk.symm.trans epochOk')
  by_cases startSame : startEpoch = computeEpochAtSlot preset slot
  · -- A start of the call's epoch was checked at or before this call, which gives the target.
    have startRead := justified_of_targetChecked ctx good nBound
      (startInv.2.2 _ epochOk (startSame ▸ startOk)) (epochs _ epochOk).2 receiver kBound ready
      sameEpoch
    obtain ⟨_, rootHeld, -⟩ := found_of_blockEpoch rootOk
    obtain ⟨_, startHeld, startIs⟩ := found_of_blockEpoch startOk
    have rootAbove := Store.isAncestor_terminal_of_getAncestorRoots walked
      (by simp : after.confirmedRoot ∈ chain ++ after.confirmedRoot :: later)
    have headRead := Store.getCheckpointBlock_of_ancestor_epoch startHeld
      (Store.isAncestor_trans rootHeld startHeld descends rootAbove)
      (le_of_eq (by rw [startIs, startSame])) startRead
    obtain ⟨epoch', targetRoot, epochOk', targetRead, rfl⟩ :=
      Store.getCurrentTarget_eq_ok_iff.mp targetOk
    obtain rfl := Except.ok.inj (epochOk.symm.trans epochOk')
    exact absurd
      (congrArg₂ Checkpoint.mk sameEpoch (Except.ok.inj (headRead.symm.trans targetRead))) other
  -- Otherwise this call passed the no-conflict test, or the current-target test that implies it.
  have check : ((e.world n).state u).willNoConflictingCheckpointBeJustified config head.root =
      .ok true := by
    rcases tests with old | current
    · exact (old.2.2.2 offStart).1
    · by_cases rootSame : rootEpoch = computeEpochAtSlot preset slot
      · exact noConflict_of_currentTarget ctx.incrementPositive (current.2.1 rootSame startSame)
      · exact (current.2.2 rootSame).2 offStart
  obtain ⟨slot', begin, slotOk', -, beginOk, atSlot⟩ := ctx.atSlots i n calls.1
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
  rcases Execution.target_or_later_duty_of_noConflictingCheckpoint ctx.anchored ctx.start
      ctx.anchorSlot ctx.sound ctx.fits ctx.windows ctx.parameters ctx.roots ctx.bounded good.blocks
      good.agree (by rw [ctx.anchorEpochOk]; exact ctx.pinned) ctx.caller receiver headOk check
      targetOk (reserved slot slotOk offStart)
      (by rw [targetEpoch, anchorRun.justifiedCheckpointOk]; exact (epochs _ epochOk).2) slotOk
      beginOk atSlot nBound kBound ready sameTarget with
    eq | ⟨v, honest, j, data, duty, dataTarget, low, before⟩
  · exact absurd eq other
  · exact sourceRead_of_signer ctx good nBound onChain callerParent receiver kBound parentCovers
      after' honest duty dataTarget low before

/-- Each member of a one-confirmed segment of a call's head chain is covered, or evidence holds. -/
theorem segmentMembers_cover [DecidablePred (· ∈ J)] {Δ : ℕ} {anchor : Store preset fork}
    {limit : ℕ} {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads up to the horizon hold.
    (good : Good (e := e) horizon limit)
    -- The next consensus fork, if any, starts after the horizon.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the run, at event `n`, turns the rule's store `fcr` into `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is by the limit.
    (nBound : (e.world n).time ≤ limit)
    -- Take the call's head and slot, the base, the balance source and the walk's two parts.
    {head : ForkChoiceNode} {slot : Slot} {base : Root} {source : BeaconState preset fork}
    {members later : List Root}
    -- The caller's head at the call is `head`.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's current slot is `slot`.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The balance source is the state of the call's observed justified checkpoint.
    (sourceOk : ((e.world n).state u).checkpointState
      after.currentEpochObservedJustifiedCheckpoint = .ok source)
    -- The members lie on the head's chain, from just above the base, oldest first.
    (walked : ((e.world n).state u).getAncestorRoots head.root base = .ok (members ++ later))
    -- Each member passes the call's one-confirmation test, read with the balance source.
    (confirmedAll : ∀ member ∈ members,
      ((e.world n).state u).isOneConfirmed config (optimistic n) head.root source
        (((e.world n).state u).tallyVotes source) member = .ok true)
    -- An assumption on the run: the obligations of each member, as for a walked member.
    (obligations : ∀ member ∈ members,
      MemberObligations (e := e) u n head.root source slot member limit)
    -- Take each member whose block and parent block the caller's store holds.
    (onChainAll : ∀ member ∈ members, ∀ (block parent : BeaconBlock preset fork),
      ((e.world n).state u).block member = .ok block →
      ((e.world n).state u).block block.parentRoot = .ok parent →
      -- The observed checkpoint is on the parent's chain, at most two epochs before the parent's.
      SourceOnParentChain ((e.world n).state u) after.currentEpochObservedJustifiedCheckpoint
        block.parentRoot parent)
    -- An assumption on the segment: each member's parent has the early read.
    --
    -- Near receivers justified after the source's epoch and before the target's read the source.
    --
    -- Or two honest stores collide by the limit.
    (earlyReads : EarlyEpochReads (e := e) u n head.root members
      after.currentEpochObservedJustifiedCheckpoint limit)
    -- An assumption on the segment: each member's parent has the call-epoch read.
    --
    -- Near receivers justified at the target's epoch but not at the target read the source.
    --
    -- Or two honest stores collide by the limit.
    (callEpochReads : CallEpochReads (e := e) u n head.root members
      after.currentEpochObservedJustifiedCheckpoint limit)
    -- Take a historical block, two epochs, and the first slot and time of the call's epoch.
    {historical : Root} {epoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    -- The historical block is at or below the base.
    (historicalBelow : ((e.world n).state u).isAncestor { root := base }
      { root := historical } = .ok true)
    -- The caller's current epoch is `epoch`.
    (epochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch)
    -- The historical block's epoch is `historicalEpoch`.
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    -- The historical block, and so the base, is of the epoch before the call's or a later one.
    (near : epoch.toNat ≤ historicalEpoch.toNat + 1)
    -- The call's epoch starts at slot `epochStart`.
    (epochStartOk : computeStartSlotAtEpoch preset epoch = .ok epochStart)
    -- That slot starts at time `epochStartTime`.
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    -- The historical block covers honest heads from the start of the call's epoch to the call.
    (historyCovers : HonestHeadsCover (e := e) historical epochStartTime.toNat (e.world n).time)
    -- The base covers honest heads from the call through time `limit`.
    (baseCovers : HonestHeadsCover (e := e) base (e.world n).time (limit + 1))
    -- Each member is viable at each time `T` from the call to the limit, once all are covered.
    (viable : ∀ T, (e.world n).time ≤ T → T ≤ limit →
      -- Every member covers honest heads from the call to before time `T`.
      (∀ member ∈ members, HonestHeadsCover (e := e) member (e.world n).time T) →
      -- Each member is then viable at `T`, with a justified epoch at most `epoch` in the tree case.
      ∀ member ∈ members, RootViableAt (e := e) member T epoch) :
    -- Every member covers honest heads from the call through time `limit`.
    (∀ member ∈ members, HonestHeadsCover (e := e) member (e.world n).time (limit + 1)) ∨
      -- Or one of the five evidence alternatives holds by the limit.
      Bad (e := e) pre limit := by
  -- An induction on time and along the segment covers the members one by one.
  have upToDate := ctx.upToDate n (List.mem_of_getElem? calls.1)
  obtain ⟨slot', begin, slotOk', -, beginOk, timeEq⟩ := ctx.atSlots i n calls.1
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
  have reach := fun k w (hw : w ∈ J) =>
    e.reachable (fun a ha => (ctx.start a ha) ▸ Store.Reachable.anchor ctx.anchored) k w hw
  have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := ctx.exitWindow
    omega
  obtain ⟨_, historicalKnown, -⟩ := found_of_blockEpoch historicalEpochOk
  by_cases collision : HonestCollision (e := e) limit
  · exact .inr (.inl collision)
  -- An induction on time and along the segment.
  refine Execution.walk_covers members (parentOrSelf ((e.world n).state u))
    (parentOrSelf_of_walk walked) baseCovers ?_
  intro T hT earlier m hm parentCovers
  by_cases early : T + 1 ≤ (e.world n).time
  · exact .inl fun _ low high => absurd high (by omega)
  have callerTime : (e.world n).time ≤ T := by omega
  have collisionAt : HonestCollision (e := e) T → HonestCollision (e := e) limit :=
    fun ⟨a, ha, b, hb, i, j, hi, hj, rest⟩ => ⟨a, ha, b, hb, i, j, hi.trans hT, hj.trans hT, rest⟩
  have memWalk : m ∈ members ++ later := List.mem_append_left later hm
  -- The member's reads, from its confirmation.
  obtain ⟨support, threshold, supportOk, thresholdOk, -⟩ :=
    Store.exists_threshold_lt_of_isOneConfirmed (confirmedAll m hm)
  obtain ⟨s, block, parent, boost, first, last, maximum, discount, adversary, sOk, blockOk,
    parentOk, boostOk, firstOk, lastOk, maximumOk, discountOk, adversaryOk⟩ :=
    Store.computeSafetyThreshold_eq_ok thresholdOk
  obtain rfl : slot = s := Except.ok.inj (slotOk.symm.trans sOk)
  obtain ⟨beforeBlock, participants, -, beforeOk, participantsOk, -, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount blockOk parentOk
      firstOk discountOk
  obtain ⟨shift, margin, runReserve, reserveAll, late, newlyActive⟩ :=
    obligations m hm block parent first last beforeBlock boost maximum support discount
      adversary participants blockOk parentOk boostOk firstOk lastOk beforeOk maximumOk
      participantsOk supportOk discountOk adversaryOk
  obtain ⟨x, hx, mRef, referenceSlot, finish, referenceTime, referenceUpToDate, referenceSlotOk,
    finishOk⟩ := ctx.reference
  rw [show parentOrSelf ((e.world n).state u) m = block.parentRoot by
    simp [parentOrSelf, blockOk]] at parentCovers
  -- The member's near exit bound at time T, or a collision.
  have onChain := onChainAll m hm block parent blockOk parentOk
  -- The drift bound of the member's excess, from the reserve over the runs from the source.
  have drift := (Execution.windowMarginDriftNear_of_runDriftReserve ctx.anchored ctx.start
    ctx.anchorSlot ctx.sound ctx.slots ctx.positive (by have := ctx.parameters.roots; omega)
    ctx.roots ctx.unslashed ctx.bounded forkWindow ctx.caller nBound sourceOk onChain
    runReserve).resolve_right collision
  have within := source_within ctx nBound sourceOk parentOk onChain.1
  rcases Execution.receiverWindowExitsNear_of_sourceOnParentChain ctx.anchored ctx.start
      ctx.anchorSlot ctx.positive ctx.exitWindow ctx.caller callerTime sourceOk within
      parentOk firstOk onChain parentCovers
    with exits | collision
  swap
  · exact .inr (.inl (collisionAt collision))
  -- The source reads of the member's later windows at time T, or a collision.
  rcases Execution.sourceWindowReadsAbove_of_sourceOnParentChain ctx.anchored ctx.start
      ctx.anchorSlot ctx.positive ctx.exitWindow ctx.caller callerTime sourceOk within
      parentOk onChain (fun w hw k c s le => ctx.ceiling w hw k c s (le.trans hT))
      (fun gloas => e.honestRegistries_of_room ctx.slots gloas ctx.anchored ctx.start
        (UInt64.le_of_eq ctx.anchorSlot) ctx.sound
        (fun w hw k ep le => ctx.bounded w hw k ep (le.trans hT)) (ctx.room gloas))
    with sourceReads | collision
  swap
  · exact .inr (.inl (collisionAt collision))
  -- The member's relations in the caller's store.
  obtain ⟨-, baseBlock, -, baseFound, -⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots walked (by simp) memWalk
  have baseHeld := Store.block_ok_iff.mp baseFound
  have headDescends : ((e.world n).state u).isAncestor ⟨head.root, .pending⟩ ⟨m, .pending⟩ =
      .ok true := by
    obtain ⟨older, newer, split⟩ := List.append_of_mem memWalk
    exact (Store.parentRoot_of_getAncestorRoots (split ▸ walked) blockOk).2.1
  have historicalBelowParent := Store.isAncestor_trans baseHeld historicalKnown
    (parent_above baseHeld walked hm blockOk) historicalBelow
  have membership := Execution.votersInHeadWindow_of_newlyActive ctx.anchored ctx.start
    (UInt64.le_of_eq ctx.anchorSlot) ctx.positive ctx.minLookahead maxLookahead ctx.ring
    (fun w hw k low high => newlyActive w hw k low (high.trans hT))
  -- The member is viable at each time up to `T`, since every member is covered up to it.
  have viableAt : ∀ T', (e.world n).time ≤ T' → T' ≤ T →
      HonestHeadsCover (e := e) m (e.world n).time T' →
        RootViableAt (e := e) m T' (computeEpochAtSlot preset slot) :=
    fun T' low high _ => viable T' low (high.trans hT)
      (fun m' hm' => honestHeadsCover_mono (earlier m' hm') le_rfl high) m hm
  -- Each near receiver justified by the call's epoch reads the source checkpoint.
  have parentHeld := Store.block_ok_iff.mp parentOk
  have memberHeld := Store.block_ok_iff.mp blockOk
  have callerDescends : ((e.world n).state u).isAncestor ⟨head.root, .pending⟩
      ⟨block.parentRoot, .pending⟩ = .ok true :=
    Store.isAncestor_trans memberHeld parentHeld headDescends
      (Store.isAncestor_pending_parent_of_slot_lt memberHeld parentHeld
        ((reach n u ctx.caller).parentsBelow (UInt64.le_of_eq ctx.anchorSlot)
          (ctx.absent u ctx.caller n nBound) m block parent memberHeld parentHeld))
  obtain ⟨headBlock, headHeld, -⟩ := Store.slot_le_of_isAncestor memberHeld headDescends
  obtain ⟨target, targetOk⟩ := currentTarget_exists ctx.toCallsCtx calls.1 nBound headHeld
  have targetEpoch : target.epoch = computeEpochAtSlot preset slot :=
    (Store.epoch_eq_of_getCurrentTarget epochOk targetOk).trans
      (Store.getCurrentStoreEpoch_eq slotOk epochOk)
  have reads : NearJustifiedReadsSource (e := e) block.parentRoot parent n T
      after.currentEpochObservedJustifiedCheckpoint (computeEpochAtSlot preset slot) := by
    intro w hw k receiverHead receiverEpoch low high receiverUpToDate receiverHeadOk
      receiverParent receiverDescends receiverEpochOk receiverNear boundLe
    have kBound : (e.world k).time ≤ limit := high.trans hT
    -- The receiver is justified at least at the source's epoch.
    have ordered := observed_epoch_le_justified_of_finality ctx.toCallsCtx ctx.sync ctx.admitted
      ctx.fits good.blocks good.finality calls hw low kBound receiverUpToDate
    refine .inl ⟨ordered, ?_⟩
    exact (justifiedRead_of_call ctx.toCallsCtx good.agree ctx.bounded calls nBound onChain
      parentHeld callerDescends targetOk
      (earlyReads m hm block parent target blockOk parentOk targetOk) hT
      (callEpochReads T callerTime hT earlier m hm block parent target blockOk parentOk targetOk)
      hw low high receiverUpToDate receiverHeadOk receiverParent receiverDescends receiverEpochOk
      receiverNear ordered (targetEpoch ▸ boundLe)).resolve_right collision
  -- The member's step at time T.
  rcases Execution.honestHeadsCover_of_viableAt
      (room := ctx.room)
      ctx.minLookahead maxLookahead ctx.ring ctx.half
      (fun v hv s c d a b early le => ctx.votes v hv s c d a b early (le.trans hT))
      ⟨ctx.sync, ctx.slots, fun v hv w hw n k le => ctx.admitted v hv w hw n k (le.trans hT),
        ctx.fits, fun w hw s st a b le => ctx.prompt w hw s st a b (le.trans hT)⟩
      (fun w hw k le => ctx.windows w hw k (le.trans hT)) membership
      ctx.toAnchorCtx ctx.sound ctx.caller upToDate
      ⟨head, headOk, rfl⟩ slotOk beginOk timeEq blockOk parentOk sourceOk boostOk firstOk lastOk
      beforeOk maximumOk participantsOk within.indexable
      (Store.Reachable.checkpointState_aligned ctx.sound (reach n u ctx.caller) ctx.maxAligned
        sourceOk)
      ctx.increment supportOk discountOk adversaryOk margin callerTime
      sourceReads
      (drift.of_le hT)
      (reserveAll x hx mRef referenceSlot finish referenceTime referenceUpToDate referenceSlotOk
        finishOk)
      hx (hT.trans referenceTime) referenceUpToDate referenceSlotOk finishOk
      (fun w hw k ep le => ctx.bounded w hw k ep (le.trans hT))
      (fun w hw k le => ctx.roots w hw k (le.trans hT))
      (fun w hw k s le => ctx.unslashed w hw k s (le.trans hT))
      (fun w hw k c s le => ctx.ceiling w hw k c s (le.trans hT)) ctx.scoreFits
      ctx.parameters ctx.genesis pre (fun w hw k le => ctx.heldEarly w hw k (le.trans hT))
      (fun w hw k le => ctx.enough w hw k (le.trans hT))
      (fun w hw k le => ctx.terminal w hw k (le.trans hT)) headDescends
      historicalBelowParent epochOk historicalEpochOk near epochStartOk epochStartTimeOk
      historyCovers
      (fun a ha i le => ctx.absent a ha i (le.trans hT)) parentCovers
      ctx.fit viableAt reads exits (fun w hw k ep st lo hi => late w hw k ep st lo (hi.trans hT))
    with covered | collision | historicalEvidence
  · exact .inl covered
  · exact .inr (.inl (collisionAt collision))
  · obtain ⟨w, hw, i, k, ik, hk, rest⟩ := historicalEvidence
    exact .inr (.inr (.inl ⟨w, hw, i, k, ik, hk.trans hT, rest⟩))

/-- Every member of an accepted walk is covered by honest heads from the call to the limit. -/
theorem walkMembers_cover [DecidablePred (· ∈ J)]
    -- The delay, the anchor's store, the limit, the horizon and the anchor's justified epoch.
    {Δ : ℕ} {anchor : Store preset fork}
    {limit : ℕ} {horizon anchorEpoch : Epoch}
    -- A run of states to the anchor state, the caller, its events and its first slot.
    {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads up to the horizon hold.
    (good : Good (e := e) horizon limit)
    -- The next fork, if there is one, starts after the horizon.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- A call number, an event, and the rule's store before and after the call.
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- Call `i` of the caller is at event `n`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- The call is at or before the limit.
    (nBound : (e.world n).time ≤ limit)
    -- The root that each earlier call stores satisfies the call invariant at that call.
    (earlier : ∀ i' < i, ∀ n' fcr' after',
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i' n' fcr' after' →
      CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n' after'.confirmedRoot)
    -- The head, the slot, the start, the source of balances, and the roots of the walk.
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {source : BeaconState preset fork}
    {chain later : List Root}
    -- The caller's store computes the head.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The caller's store reads its current slot.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The call selects the start.
    (selects : ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot
      head.root slot start)
    -- The stored root passes the checkpoint tests of the walk from the start.
    (checked : ((e.world n).state u).FastConfirmationChecked config after head.root start
      after.confirmedRoot)
    -- The source is the state of the call's observed checkpoint.
    (sourceOk : ((e.world n).state u).checkpointState
      after.currentEpochObservedJustifiedCheckpoint = .ok source)
    -- The walk from the start to the head passes `chain`, then the stored root.
    (walked : ((e.world n).state u).getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later))
    -- Each root of `chain`, and the stored root, is one-confirmed with the source.
    (confirmedAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ((e.world n).state u).isOneConfirmed config (optimistic n) head.root source
        (((e.world n).state u).tallyVotes source) member = .ok true)
    -- The call's assumed obligations hold, with no margin.
    (obligations : CallObligations (e := e) 0 limit u optimistic n fcr after)
    -- The start has the call invariant, with no margin.
    (startInv : CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n start)
    -- Up-to-date honest heads descend from the start from the call to the limit.
    (startCovers : HonestHeadsCover (e := e) start (e.world n).time (limit + 1))
    -- The call has the checkpoint inputs for the stored root from the start.
    (inputs : CallCheckpointInputs (e := e) 0 anchor.finalizedCheckpoint.root u n after head
      start after.confirmedRoot)
    -- Every up-to-date honest store holds the stored root from the call to the limit.
    (holds : HonestHoldsFrom (e := e) after.confirmedRoot (e.world n).time limit)
    -- The observed checkpoint is on each walked parent's chain, in its epoch or the two before.
    (onChainAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ∀ (block parent : BeaconBlock preset fork),
      ((e.world n).state u).block member = .ok block →
      ((e.world n).state u).block block.parentRoot = .ok parent →
      SourceOnParentChain ((e.world n).state u) after.currentEpochObservedJustifiedCheckpoint
        block.parentRoot parent) :
    -- Up-to-date honest heads descend from each walked member from the call to the limit.
    (∀ m ∈ chain ++ [after.confirmedRoot],
      HonestHeadsCover (e := e) m (e.world n).time (limit + 1)) ∨
      -- Or one of the five evidence alternatives holds.
      Bad (e := e) pre limit := by
  have upToDate := ctx.upToDate n (List.mem_of_getElem? calls.1)
  obtain ⟨slot', begin, slotOk', -, beginOk, timeEq⟩ := ctx.atSlots i n calls.1
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  obtain ⟨-, recent, realizedHead, memberObligations⟩ :=
    obligations head slot start source chain later headOk slotOk selects sourceOk walked
  have reach := fun k w (hw : w ∈ J) =>
    e.reachable (fun a ha => (ctx.start a ha) ▸ Store.Reachable.anchor ctx.anchored) k w hw
  -- The root is viable at each covered time, unless stores collide or evidence holds.
  by_cases collision : HonestCollision (e := e) limit
  · exact .inr (.inl collision)
  by_cases historical : HistoricalDirectSafetyEvidence (e := e) pre limit
  · exact .inr (.inr (.inl historical))
  by_cases heldEvidence : HeldStateFinalityEvidence (e := e) pre limit
  · exact .inr (.inr (.inr (.inr (.inr heldEvidence))))
  by_cases cross : CrossStoreJustifiedEvidence (e := e) pre limit
  · exact .inr (.inr (.inr (.inr (.inl cross))))
  have rootViable : ∀ T, (e.world n).time ≤ T → T ≤ limit →
      HonestHeadsCover (e := e) after.confirmedRoot (e.world n).time T →
      RootViableAt (e := e) after.confirmedRoot T (computeEpochAtSlot preset slot) :=
    fun T low high covers =>
    (e.rootViableAt_of_checked_or_evidence pre ctx.toDutyCtx ctx.votes ctx.windows ctx.fit
      ctx.ring ctx.incrementPositive ctx.toAnchorCtx ctx.anchorEpochOk ctx.bounded ctx.roots
      ctx.absent ctx.pinned ctx.signedAll good.quorum ctx.unslashed ctx.terminal
      ctx.anchorGenesis ctx.parameters ctx.genesis ctx.heldEarly ctx.enough ctx.included
      ctx.ceiling ctx.scoreFits ctx.weights ctx.supply ctx.caller upToDate slotOk beginOk timeEq
      headOk inputs walked recent realizedHead startCovers holds T low high covers
      ctx.room).resolve_right
      (not_or.mpr ⟨collision, not_or.mpr ⟨historical, not_or.mpr ⟨heldEvidence, cross⟩⟩⟩)
  -- Checkpoints justified between the source's epoch and the call's read the source.
  have earlyReads := earlyEpochReads_of_walk ctx good calls nBound earlier headOk slotOk
    selects checked onChainAll walked
  -- The start's recent historical root, from the call invariant at the start.
  obtain ⟨epoch, -, -, startEpoch, epochOk, -, -, startEpochOk, recentStart, -⟩ := checked
  obtain ⟨historical, historicalEpoch, epochStart, epochStartTime, startBelow,
    historicalEpochOk, near, epochStartOk, epochStartTimeOk, historyCovers⟩ :=
    startInv.2.1 epoch startEpoch epochOk startEpochOk recentStart
  obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
  have walkedAll : ((e.world n).state u).getAncestorRoots head.root start =
      .ok ((chain ++ [after.confirmedRoot]) ++ later) := by
    simpa using walked
  -- The walk is a one-confirmed segment above the start, which covers honest heads from the call.
  refine segmentMembers_cover ctx good forkWindow calls nBound headOk slotOk sourceOk walkedAll
    confirmedAll memberObligations onChainAll earlyReads
    (callEpochReads_of_walk ctx good calls nBound headOk slotOk inputs startInv startCovers
      onChainAll walked) startBelow epochOk historicalEpochOk near
    epochStartOk epochStartTimeOk (honestHeadsCover_mono historyCovers le_rfl (by omega))
    startCovers ?_
  -- Each member is viable wherever the root is.
  intro T low high coversAll m hm w hw k nodes hd atTime ready receiverHead tree
  obtain ⟨block, blockFound⟩ : ∃ block, ((e.world n).state u).blocks[m]? = some block := by
    obtain ⟨b, -, found, -, -⟩ := Store.slot_lt_of_mem_getAncestorRoots walkedAll (by simp)
      (List.mem_append_left later hm)
    exact ⟨b, Store.block_ok_iff.mp found⟩
  have kLow : (e.world n).time ≤ (e.world k).time := by omega
  have kHigh : (e.world k).time ≤ limit := by omega
  have below : ((e.world k).state w).isAncestor ⟨after.confirmedRoot, .pending⟩
      ⟨m, .pending⟩ = .ok true :=
    Store.isAncestor_of_same_blocks (reach k w hw)
      (fun r b c hb hc => good.blocks u ctx.caller w hw n k nBound kHigh r b c hb hc)
      blockFound
      ((reach n u ctx.caller).anchorSlot_le (UInt64.le_of_eq ctx.anchorSlot) blockFound)
      (holds w hw k kLow kHigh ready) (root_descends_of_walk walked hm)
  -- A member below the justified block stays there; otherwise the root's epoch bound carries.
  rcases rootViable T low high (coversAll after.confirmedRoot (by simp)) w hw k nodes hd atTime
      ready receiverHead tree with above | ⟨inTree, early⟩
  · obtain ⟨_, memberFound⟩ := Store.held_of_isAncestor below
    obtain ⟨_, rootFound, -⟩ := Store.slot_le_of_isAncestor memberFound below
    exact .inl (Store.isAncestor_trans rootFound memberFound above below)
  · exact (Store.viable_of_ancestor tree below (.inr inTree)).imp_right fun memberIn =>
      ⟨memberIn, early⟩

end ConfirmedCalls

end EthLib.Consensus.Models.Network
