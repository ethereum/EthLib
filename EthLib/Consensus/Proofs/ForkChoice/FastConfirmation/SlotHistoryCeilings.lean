-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: fast-confirmation stake ceilings from slot histories

Bounded per-slot deposit and load histories discharge both fast-confirmation stake ceilings.

Honest checkpoint reads through the deadline fit the chain budget, known equivocators included.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models EthLib.Consensus.Models.Network

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {a : BeaconState preset fork} {b : BeaconBlock preset fork} {s : Store preset}
  {t : Slot} {horizon : Epoch} {start : RunStart} {step : BlockStep} {limits : BlockLimits}
  {budget epochs endEpoch : ℕ}

/-- A checkpoint first cached by an attestation is no later than the clock epoch. -/
private theorem cached_or_target {after : Store preset} {vote : Attestation preset fork}
    {source : AttestationSource fork} {key : Checkpoint} {q : ForkedBeaconState preset}
    -- The store accepts the attestation.
    (accepted : s.onAttestation config checks vote source = .ok after)
    -- The store reads the current slot.
    (clock : s.getCurrentSlot config = .ok t)
    -- The checkpoint is in the cache after the vote.
    (found : after.checkpointStates[key]? = some q) :
    -- The entry was there before the vote, or its epoch is within the clock bound.
    s.checkpointStates[key]? = some q ∨ key.epoch.toNat ≤ (computeEpochAtSlot preset t).toNat := by
  -- Only the target insertion can change the cache, not the update of the latest votes.
  obtain ⟨stored, -, voters, valid, -, save, -, -, -, -, -, rfl⟩ :=
    Store.onAttestation_steps accepted
  change stored.checkpointStates[key]? = some q at found
  rcases Store.storeTargetCheckpointState_eq_ok_iff.mp save with ⟨-, rfl⟩ | ⟨state, -, -, rfl⟩
  · exact .inl found
  · rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      obtain rfl := Checkpoint.eq_of_compare_eq same
      obtain ⟨-, epoch, -, current, read, past⟩ := Store.validateOnAttestation_ok valid
      rw [clock, Except.ok.injEq] at read
      subst current
      rw [epoch]
      exact .inr (epoch_le_of_slot_le _ _ (UInt64.lt_iff_toNat_lt.mp past).le)
    · exact .inl found

/-- Every cached epoch is at most the epoch of a forward clock. -/
private theorem cached_epoch_le {key : Checkpoint} {q : ForkedBeaconState preset}
    -- No tick sets the store clock back.
    (forward : Store.ForwardReachable config a b s)
    -- The clock reads this slot.
    (clock : s.getCurrentSlot config = .ok t)
    -- The store holds the checkpoint state.
    (found : s.checkpointStates[key]? = some q) :
    -- The cache key names an epoch no later than that of the current slot.
    key.epoch.toNat ≤ (computeEpochAtSlot preset t).toNat := by
  have positive := Store.slotDuration_pos clock
  induction forward generalizing t with
  | anchor made =>
    obtain ⟨root, -, cache⟩ := getForkchoiceStore_checkpointStates made
    rw [cache, Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      obtain rfl := Checkpoint.eq_of_compare_eq same
      rw [getCurrentSlot_getForkchoiceStore positive made, Except.ok.injEq] at clock
      subst t
      exact Nat.le_refl _
    · simp at found
  | tick previous later ticked ih =>
    obtain ⟨old, read⟩ := previous.exists_getCurrentSlot positive
    rw [(Store.onTick_checkpointStates_latestMessages ticked).1] at found
    have le := Store.getCurrentSlot_le_of_onTick later ticked read clock
    exact (ih read found).trans (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le))
  | block _ added ih =>
    rw [(Store.onBlock_sameClock added).getCurrentSlot] at clock
    rw [(Store.onBlock_checkpointStates_latestMessages added).1] at found
    exact ih clock found
  | attestation _ accepted ih =>
    rw [(Store.onAttestation_sameClock accepted).getCurrentSlot] at clock
    exact (cached_or_target accepted clock found).elim (ih clock) id
  | attesterSlashing _ slashed ih =>
    rw [(Store.onAttesterSlashing_sameClock slashed).getCurrentSlot] at clock
    rw [(Store.onAttesterSlashing_checkpointStates_latestMessages slashed).1] at found
    exact ih clock found
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih clock found
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih clock found

/-- The slot of a child is a fresh charge, even when its parent skipped slots. -/
private theorem extend_charge {lo mid hi spent extra : ℕ} {cost : ℕ → ℕ}
    -- The parent lies between the anchor and the child.
    (lower : lo ≤ mid) (later : mid < hi)
    -- Charges through the parent fit its interval.
    (prior : spent ≤ ∑ i ∈ Finset.Ioc lo mid, cost i)
    -- The child fits its own slot.
    (charge : extra ≤ cost hi) :
    -- The extended interval pays for both amounts.
    spent + extra ≤ ∑ i ∈ Finset.Ioc lo hi, cost i := by
  have fresh : hi ∉ Finset.Ioc lo mid := fun mem => later.not_ge (Finset.mem_Ioc.mp mem).2
  have subset : insert hi (Finset.Ioc lo mid) ⊆ Finset.Ioc lo hi := by
    intro i mem
    rcases Finset.mem_insert.mp mem with rfl | old
    · exact Finset.mem_Ioc.mpr ⟨lower.trans_lt later, le_rfl⟩
    · obtain ⟨above, below⟩ := Finset.mem_Ioc.mp old
      exact Finset.mem_Ioc.mpr ⟨above, below.trans later.le⟩
  refine Nat.le_trans ?_ (Finset.sum_le_sum_of_subset (f := cost) subset)
  rw [Finset.sum_insert fresh, Nat.add_comm]
  exact Nat.add_le_add charge prior

/-- The charges through a held slot fit the allowance for the full interval. -/
private theorem within_allowance {lo mid hi spent limit : ℕ} {cost : ℕ → ℕ}
    -- The held slot is no later than the end of the interval.
    (le : mid ≤ hi)
    -- The charges through the held slot cover the amount spent.
    (used : spent ≤ ∑ i ∈ Finset.Ioc lo mid, cost i)
    -- The charges of the full interval fit the limit.
    (total : (∑ i ∈ Finset.Ioc lo hi, cost i) ≤ limit) :
    -- The amount spent fits the limit.
    spent ≤ limit :=
  used.trans ((Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc_right le)).trans total)

/-- Slots that end before the next fork epoch stay at the fork of the state. -/
private theorem advanceSlotsAcross_fork_of_before {slot : ℕ}
    -- No upgrade is due through `slot`.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      slot < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The following holds for every count of slots and every two states `q` and `after`.
    ∀ (count : ℕ) {q : BeaconState preset fork} {after : ForkedBeaconState preset},
      -- The slots end by `slot`.
      q.slot.toNat + count ≤ slot →
      -- The slots succeed.
      advanceSlotsAcross config checks count { fork, state := q } = .ok after →
      -- The state reached is at the same fork.
      after.fork = fork
  | 0, _, _, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | count + 1, q, after, within, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    rw [advanceSlotAcross_of_before fun next mem => by
      have := early next mem
      omega] at reachedOk
    cases advanced : advanceSlot config checks q with
    | error => simp [advanced, Except.map] at reachedOk
    | ok r =>
      simp only [advanced, Except.map, Except.ok.injEq] at reachedOk
      subst reachedOk
      exact advanceSlotsAcross_fork_of_before early count
        (by rw [advanceSlot_slot advanced]; omega) rest

/-- Slots that end before the next fork epoch have their backlogs fit, since none reaches PQ. -/
private theorem slotBacklogsBounded_of_before {slot count : ℕ} {q : BeaconState preset fork}
    -- No upgrade is due through `slot`.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      slot < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The slots end by `slot`.
    (within : q.slot.toNat + count ≤ slot) :
    -- At each slot whose upgrades reach PQ, the consolidation backlog fits.
    SlotBacklogsBounded config checks { fork, state := q } count := by
  intro steps below reached reachedOk next nextOk late electra before
  exfalso
  have same := advanceSlotsAcross_fork_of_before early steps (by omega) reachedOk
  have slot := advanceSlotsAcross_slot steps reachedOk
  obtain ⟨_, r⟩ := reached
  dsimp only at same slot before nextOk
  subst same
  rw [advanceSlotAcross_of_before fun next mem => by
    have := early next mem
    omega] at nextOk
  cases advanced : advanceSlot config checks r with
  | error => simp [advanced, Except.map] at nextOk
  | ok after =>
    simp only [advanced, Except.map, Except.ok.injEq] at nextOk
    subst nextOk
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before late)

/-- Each held state has a chain whose charges fit the slots through that state. -/
private theorem held_chain {cost : ℕ → ChainSpend}
    -- All handlers use the same checks and a forward clock.
    (forward : Store.ForwardReachableWith config checks a b s)
    -- The clock reads this slot.
    (clock : s.getCurrentSlot config = .ok t)
    -- The fork is a consensus fork.
    (consensus : fork.consensus = fork)
    -- No upgrade is due through the clock slot.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      t.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Each block after the anchor fits the block limits and its slot charge.
    (blocks : ∀ (r : Root) (x : BeaconBlock preset fork),
      s.blocks.get? r = some { fork, value := x } → x ≠ b →
      BlockBounded limits x.body ∧ blockSpend x.body ≤ cost x.slot.toNat)
    -- The signer bound holds through the clock slot from each held state.
    (signers : ∀ (r : Root) (q : BeaconState preset fork),
      s.blockStates.get? r = some { fork, state := q } →
      SignersAtEnds config checks { fork, state := q } (t.toNat - q.slot.toNat))
    {root : Root} {state : BeaconState preset fork}
    -- The store holds this block state.
    (held : s.blockStates[root]? = some { fork, state }) :
    -- A chain of bounded blocks reaches the state from the anchor.
    ∃ count spent,
      ChainReaches config checks limits { fork, state := a } count spent { fork, state } ∧
      -- Its deposits fit the charges through its last slot.
      spent.deposits ≤ (∑ i ∈ Finset.Ioc a.slot.toNat state.slot.toNat, (cost i).deposits) ∧
      -- The same interval covers its load.
      spent.load ≤ ∑ i ∈ Finset.Ioc a.slot.toNat state.slot.toNat, (cost i).load := by
  -- Parent induction follows only the selected branch of the store.
  refine forward.reachable.blockState_induction forward.blockStatesFromParents
    (fun _ q => ∃ count spent,
      ChainReaches config checks limits { fork, state := a } count spent { fork, state := q } ∧
      spent.deposits ≤ (∑ i ∈ Finset.Ioc a.slot.toNat q.slot.toNat, (cost i).deposits) ∧
      spent.load ≤ ∑ i ∈ Finset.Ioc a.slot.toNat q.slot.toNat, (cost i).load) ?_ ?_ held
  · exact fun _ _ => ⟨0, 0, .start, Nat.zero_le _, Nat.zero_le _⟩
  intro r x parent child other engine signed found saved different same message base ok prior
  subst other
  subst x
  obtain ⟨bounded, charge⟩ := blocks r _ found different
  obtain ⟨count, spent, chain, deposits, load⟩ := prior
  obtain ⟨past, slot⟩ := stateTransition_slot ok
  have lower := UInt64.le_iff_toNat_le.mp (forward.reachable.anchorSlot_le_of_blockState base)
  have later := UInt64.lt_iff_toNat_lt.mp past
  have upper := forward.forwardReachable.slot_le_of_blockState_of_getCurrentSlot saved clock
  rw [slot, UInt64.le_iff_toNat_le] at upper
  -- A child needs only the prefix of the slot checks ending at its own slot.
  have length := Nat.sub_le_sub_right upper parent.slot.toNat
  have backlogs := slotBacklogsBounded_of_before (checks := checks) (q := parent)
    (count := signed.message.slot.toNat - parent.slot.toNat) early (by omega)
  rw [← stateTransitionAcross_of_before consensus
    (fun next member => upper.trans_lt (early next member))] at ok
  refine ⟨_, _, chain.block bounded (fun i lt => signers _ _ base i (lt.trans_le length))
    backlogs ok, ?_, ?_⟩
  · rw [slot, ChainSpend.add_deposits]
    exact extend_charge lower later deposits charge.1
  · rw [slot, ChainSpend.add_load]
    exact extend_charge lower later load charge.2

/-- A cached state follows a held state by empty slots within the clock bound. -/
private theorem cached_advance {key : Checkpoint} {q : BeaconState preset fork}
    -- The store uses fixed checks and a forward clock.
    (forward : Store.ForwardReachableWith config checks a b s)
    -- The clock reads this slot.
    (clock : s.getCurrentSlot config = .ok t)
    -- No upgrade is due through the clock slot.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      t.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The checkpoint read succeeds.
    (read : s.checkpointState key = .ok { fork, state := q }) :
    -- The store holds the block state at the checkpoint root.
    ∃ base : BeaconState preset fork,
      s.blockStates[key.root]? = some { fork, state := base } ∧
      -- Advancing at most to the clock gives the state that the cache returned.
      ∃ n ≤ t.toNat - base.slot.toNat,
        advanceSlotsAcross config checks n { fork, state := base } = .ok { fork, state := q } := by
  have found := Store.checkpointState_ok_iff.mp read
  obtain ⟨base, first, held, startOk, cases⟩ := forward.checkpointStatesFromBlocks found
  refine ⟨base, held, ?_⟩
  rcases cases with ⟨-, rfl⟩ | ⟨-, other, same, advanced⟩
  · exact ⟨0, Nat.zero_le _, rfl⟩
  subst other
  -- The target epoch bounds the endpoint even when the store has no block at that slot.
  have bound := computeStartSlotAtEpoch_le_of_epoch_le startOk
    (cached_epoch_le forward.forwardReachable clock found)
  have le := UInt64.le_iff_toNat_le.mp bound
  have across : processSlotsAcross config checks { fork, state := base } first =
      .ok { fork, state := q } := by
    rw [processSlotsAcross_of_before (fun next mem => le.trans_lt (early next mem)), advanced]
    rfl
  exact ⟨_, Nat.sub_le_sub_right le _, (processSlotsAcross_ok_iff.mp across).2⟩

/-- Empty slots after the last block keep the whole registry within the chain budget. -/
private theorem effective_after_slots {base q : BeaconState preset fork} {first count n : ℕ}
    -- The remaining allowance meets the chain conditions.
    (conditions : ChainConditions preset config start step budget epochs endEpoch)
    -- The conditions cover the chain window.
    (fits : first + epochs ≤ endEpoch)
    -- The last block state meets the bounds.
    (holds : ChainHolds config start step budget first count base)
    -- The current slot is within the chain window.
    (within : t.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ first + epochs)
    -- The last block state is no later than the current slot.
    (past : base.slot.toNat ≤ t.toNat)
    -- Signer weight fits the active stake at epoch ends.
    (signers : SignersAtEnds config checks { fork, state := base } (t.toNat - base.slot.toNat))
    -- The backlog bound holds at each step that reaches PQ or later.
    (backlogs : SlotBacklogsBounded config checks { fork, state := base }
      (t.toNat - base.slot.toNat))
    -- The empty slots form a prefix of that interval.
    (length : n ≤ t.toNat - base.slot.toNat)
    -- The slot advance succeeds.
    (advanced : advanceSlotsAcross config checks n { fork, state := base } =
      .ok { fork, state := q }) :
    -- The budget covers all effective balances, not only those of active validators.
    effectiveBalanceSum q ≤ budget := by
  have upper : base.slot.toNat + n ≤ t.toNat := by
    rw [Nat.add_comm]
    exact Nat.add_le_of_le_sub past length
  have last := (Nat.div_le_div_right upper).trans within
  have kept : ChainHolds config start step budget first count q :=
    ChainHolds.of_advanceSlotsAcross conditions fits n holds last
      (fun i lt => signers i (lt.trans_le length))
      (fun i lt => backlogs i (lt.trans_le length)) advanced
  have epoch : (getCurrentEpoch q).toNat ≤ first + epochs := by
    rw [getCurrentEpoch_toNat, show q.slot.toNat = base.slot.toNat + n from
      advanceSlotsAcross_slot n advanced]
    exact last
  exact kept.bounded.effective_le (kept.run conditions epoch) (by omega)

variable {sources : BlockSources preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex} {last : ℕ}

/-- Through time `last`, each honest store charges its blocks to slots within the allowance.

It is an assumption on the run, and it charges the blocks of every branch that the store holds.

It also takes the signer bound from each held state. -/
def SlotHistoryBounded
    (e : Execution (honestForkChoice config checks sources a b assignment genesisTimeMs) J)
    (step : BlockStep) (limits : BlockLimits) (last : ℕ) : Prop :=
  -- At each event through `last`, take the current slot that each honest store reads.
  ∀ w ∈ J, ∀ k, let event := e.world k
    event.time ≤ last → let store := event.state w
    ∀ current, store.getCurrentSlot config = .ok current → ∃ cost : ℕ → ChainSpend,
      let slots := Finset.Ioc a.slot.toNat current.toNat
      -- The charges of the slots after the anchor fit the deposits of the allowance.
      (∑ i ∈ slots, (cost i).deposits) ≤ step.allowance.deposits ∧
      -- They also fit its load.
      (∑ i ∈ slots, (cost i).load) ≤ step.allowance.load ∧
      -- Each held block but the anchor fits the limits and spends at most the charge of its slot.
      (∀ (r : Root) (x : BeaconBlock preset fork),
        store.blocks.get? r = some { fork, value := x } → x ≠ b →
        BlockBounded limits x.body ∧ blockSpend x.body ≤ cost x.slot.toNat) ∧
      -- From each held state to the current slot, the signers fit the active balance.
      ∀ (r : Root) (q : BeaconState preset fork),
        store.blockStates.get? r = some { fork, state := q } →
        SignersAtEnds config checks { fork, state := q } (current.toNat - q.slot.toNat)

/-- Bounded slot histories bound the head weights at every honest checkpoint read. -/
private theorem headWeightAtMost_of_slotHistory {anchor : Store preset} {cap : ℕ}
    -- Honest validators run fork choice from the same anchor.
    (e : Execution (honestForkChoice config checks sources a b assignment genesisTimeMs) J)
    -- Slot duration is positive.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- The fork is a consensus fork.
    (consensus : fork.consensus = fork)
    -- The anchor initializes a store.
    (made : getForkchoiceStore config a b = .ok anchor)
    -- Every honest validator starts with that store.
    (initial : ∀ w ∈ J, e.start w = anchor)
    -- Honest stores stay within the epoch horizon through the deadline.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- No upgrade falls within the horizon.
    (early : ∀ next ∈ config.nextConsensusFork fork, horizon < next.2)
    -- The chain window covers the horizon.
    (span : horizon.toNat ≤ (getCurrentEpoch a).toNat + epochs)
    -- The conditions cover the entire chain window.
    (fits : (getCurrentEpoch a).toNat + epochs ≤ endEpoch)
    -- The chain budget fits the target cap.
    (capLe : budget ≤ cap)
    -- The preset, configuration and chain parameters meet the chain conditions.
    (conditions : ChainConditions preset config start step budget epochs endEpoch)
    -- The step covers the block limits.
    (covers : step.Covers preset limits start budget epochs)
    -- Attestations have positive inclusion delay.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- One increment fits the activation balance.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The anchor meets the chain bounds before any further block.
    (holds : ChainHolds config start step budget (getCurrentEpoch a).toNat 0 a)
    -- Each honest store through the deadline has a bounded slot history.
    (history : SlotHistoryBounded e step limits last) :
    -- Every cached checkpoint read at an honest store fits `cap` on active and equivocating stake.
    ∀ w ∈ J, ∀ k key (q : BeaconState preset fork), (e.world k).time ≤ last →
      ((e.world k).state w).checkpointState key = .ok { fork, state := q } →
      ((e.world k).state w).HeadWeightAtMost cap q := by
  have reached := e.forwardReachableWith
    (fun w hw => (initial w hw) ▸ Store.ForwardReachableWith.anchor made)
  intro w hw k key q time read
  have forward := reached k w hw
  obtain ⟨current, clock⟩ := forward.forwardReachable.exists_getCurrentSlot positive
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, clock, bind, Except.bind, pure, Except.pure]
  have horizonLe := UInt64.le_iff_toNat_le.mp (bounded w hw k _ time epochOk)
  rw [computeEpochAtSlot, UInt64.toNat_div] at horizonLe
  have within := horizonLe.trans span
  have slots : 0 < preset.SLOTS_PER_EPOCH.toNat := (by decide : 0 < 6).trans_le
    conditions.run.slots
  have before : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat := fun next mem =>
    Nat.lt_mul_of_div_lt (horizonLe.trans_lt (UInt64.lt_iff_toNat_lt.mp (early next mem))) slots
  obtain ⟨cost, deposits, load, blocks, signers⟩ := history w hw k time current clock
  obtain ⟨base, held, n, length, advanced⟩ := cached_advance forward clock before read
  obtain ⟨count, spent, chain, paid, used⟩ :=
    held_chain forward clock consensus before blocks signers held
  have past := UInt64.le_iff_toNat_le.mp
    (forward.forwardReachable.slot_le_of_blockState_of_getCurrentSlot held clock)
  have spentLe : spent ≤ step.allowance :=
    ⟨within_allowance past paid deposits, within_allowance past used load⟩
  have kept := ChainHolds.of_chainReaches conditions fits covers inclusion
    conditions.run.withdrawable increment holds chain spentLe
    ((Nat.div_le_div_right past).trans within)
  have backlogs := slotBacklogsBounded_of_before (checks := checks) (q := base) before
    (Nat.add_sub_of_le past).le
  have supply := effective_after_slots (conditions.spend spentLe) fits kept within past
    (signers _ _ held) backlogs length advanced
  exact Store.headWeightAtMost_of_effectiveBalanceSum_le _ (supply.trans capLe)

/-- Bounded slot histories give the head-weight ceiling at honest justified checkpoints. -/
theorem Execution.checkpointHeadWeightCeiling_of_slotHistory {anchor : Store preset} {cap : ℕ}
    -- Honest validators run fork choice from the same anchor.
    (e : Execution (honestForkChoice config checks sources a b assignment genesisTimeMs) J)
    -- Slot duration is positive.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- The fork is a consensus fork.
    (consensus : fork.consensus = fork)
    -- The anchor initializes a store.
    (made : getForkchoiceStore config a b = .ok anchor)
    -- Every honest validator starts with that store.
    (initial : ∀ w ∈ J, e.start w = anchor)
    -- Honest stores stay within the epoch horizon through the deadline.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- No upgrade falls within the horizon.
    (early : ∀ next ∈ config.nextConsensusFork fork, horizon < next.2)
    -- The chain window covers the horizon.
    (span : horizon.toNat ≤ (getCurrentEpoch a).toNat + epochs)
    -- The conditions cover the entire chain window.
    (fits : (getCurrentEpoch a).toNat + epochs ≤ endEpoch)
    -- The chain budget fits the target cap.
    (capLe : budget ≤ cap)
    -- The preset, configuration and chain parameters meet the chain conditions.
    (conditions : ChainConditions preset config start step budget epochs endEpoch)
    -- The step covers the block limits.
    (covers : step.Covers preset limits start budget epochs)
    -- Attestations have positive inclusion delay.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- One increment fits the activation balance.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The anchor meets the chain bounds before any further block.
    (holds : ChainHolds config start step budget (getCurrentEpoch a).toNat 0 a)
    -- Each honest store through the deadline has a bounded slot history.
    (history : SlotHistoryBounded e step limits last) :
    -- At honest justified checkpoints through `last`, weak-head weights stay within `cap`.
    CheckpointHeadWeightCeiling (e := e) cap last :=
  fun w hw k q time read =>
    headWeightAtMost_of_slotHistory e positive consensus made initial bounded early span fits capLe
      conditions covers inclusion increment holds history w hw k _ q time read

/-- Bounded slot histories give the active stake ceiling at every honest checkpoint read. -/
theorem Execution.checkpointStakeCeiling_of_slotHistory {anchor : Store preset} {cap : ℕ}
    -- Honest validators run fork choice from the same anchor.
    (e : Execution (honestForkChoice config checks sources a b assignment genesisTimeMs) J)
    -- Slot duration is positive.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- The fork is a consensus fork.
    (consensus : fork.consensus = fork)
    -- The anchor initializes a store.
    (made : getForkchoiceStore config a b = .ok anchor)
    -- Every honest validator starts with that store.
    (initial : ∀ w ∈ J, e.start w = anchor)
    -- Honest stores stay within the epoch horizon through the deadline.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- No upgrade falls within the horizon.
    (early : ∀ next ∈ config.nextConsensusFork fork, horizon < next.2)
    -- The chain window covers the horizon.
    (span : horizon.toNat ≤ (getCurrentEpoch a).toNat + epochs)
    -- The conditions cover the entire chain window.
    (fits : (getCurrentEpoch a).toNat + epochs ≤ endEpoch)
    -- The chain budget fits the target cap.
    (capLe : budget ≤ cap)
    -- The preset, configuration and chain parameters meet the chain conditions.
    (conditions : ChainConditions preset config start step budget epochs endEpoch)
    -- The step covers the block limits.
    (covers : step.Covers preset limits start budget epochs)
    -- Attestations have positive inclusion delay.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- One increment fits the activation balance.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The anchor meets the chain bounds before any further block.
    (holds : ChainHolds config start step budget (getCurrentEpoch a).toNat 0 a)
    -- Each honest store through the deadline has a bounded slot history.
    (history : SlotHistoryBounded e step limits last) :
    -- Active stake stays within `cap` at every honest checkpoint read through `last`.
    CheckpointStakeCeiling (e := e) cap last :=
  fun w hw k key q time read =>
    headWeightAtMost_of_slotHistory e positive consensus made initial bounded early span fits capLe
      conditions covers inclusion increment holds history w hw k key q time read _
      (fun _ member => .inl member)

end EthLib.Consensus.Models.Network
