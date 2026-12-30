module

public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.Transition.OnForkSchedule
public import EthLib.Consensus.Proofs.Containers.State
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.HonestAggregateIndex
import EthLib.Consensus.Proofs.Transition.MixesKept
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.TargetUpgrades
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.ForkBoundary

/-!
# Proofs: attester duty answers agree when dependent roots match

Two beacon nodes with the same dependent root return equal attester duty answers.

Otherwise, two hashed header or state inputs collide under SHA-256, or a state hashes to zero.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Queueing a validator that waits for activation keeps the RANDAO mixes. -/
private theorem mixes_queuePreActivation {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : queuePreActivation state electra index = .ok after) :
    after.randaoMixes = state.randaoMixes := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, _, _, _, lowered, _, written, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok lowered
  obtain ⟨_, rfl⟩ := setValidator_ok written
  rfl

/-- Queueing the excess of a compounding validator keeps the RANDAO mixes. -/
private theorem mixes_queueCompoundingExcess {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : Nat}
    (ok : queueCompoundingExcess state electra index = .ok after) :
    after.randaoMixes = state.randaoMixes := by
  unfold queueCompoundingExcess at ok
  cases found : state.validators.data[index]? with
  | none =>
    simp only [found, pure, Except.pure, Except.ok.injEq] at ok
    rw [ok]
  | some validator =>
    by_cases compounding : hasCompoundingWithdrawalCredential validator = true
    · simp only [found, compounding, ↓reduceIte] at ok
      obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp ok)
      rfl
    · simp only [found, compounding, pure, Except.pure] at ok
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
      rw [ok]

/-- Each upgrade to a fork across forks keeps the RANDAO mixes. -/
private theorem mixes_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    post.val.state.randaoMixes.elements = pre.state.randaoMixes.elements := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨middle, folded, _, rfl⟩ := upgradeToAltair_ok upgraded
    have kept : middle.randaoMixes.elements = state.randaoMixes.elements :=
      foldlM_ok_invariant
        (fun reached : BeaconState preset .altair =>
          reached.randaoMixes.elements = state.randaoMixes.elements)
        (fun _ _ _ held step => by
          obtain ⟨_, rfl, _⟩ := translateAttestation_spec step
          exact held) rfl folded
    exact kept
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, _, waiting, excess⟩ := upgraded
    refine foldlM_ok_invariant
      (fun reached : BeaconState preset .pectra =>
        reached.randaoMixes.elements = state.randaoMixes.elements)
      (fun _ _ _ held step => by rw [mixes_queueCompoundingExcess step]; exact held) ?_ excess
    exact foldlM_ok_invariant
      (fun reached : BeaconState preset .pectra =>
        reached.randaoMixes.elements = state.randaoMixes.elements)
      (fun _ _ _ held step => by rw [mixes_queuePreActivation step]; exact held) rfl waiting
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    rfl
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToGloas, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, onboarded⟩ := upgraded
    obtain ⟨⟨_, _, rfl⟩, _⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    rfl
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- One step of a chain writes only mixes of an epoch between the epochs of its two ends. -/
private theorem mixes_of_chainStep {before after : ForkedBeaconState preset}
    -- One step of a chain.
    (step : ChainStep config checks before after) (read : Epoch)
    -- No epoch written during the step shares `read`'s ring slot.
    (apart : ∀ written : Epoch, getCurrentEpoch before.state ≤ written →
      written ≤ getCurrentEpoch after.state →
        written % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
          read % preset.EPOCHS_PER_HISTORICAL_VECTOR) :
    -- The RANDAO mix read at `read` is unchanged.
    readCircular after.state.randaoMixes.elements read =
      readCircular before.state.randaoMixes.elements read := by
  have later := step.currentEpoch_le
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    obtain ⟨same, slot⟩ := processUpgrades_induction
      (forked := ⟨before.fork, advanced⟩)
      (property := fun reached =>
        reached.state.randaoMixes.elements = advanced.randaoMixes.elements ∧
          reached.state.slot = advanced.slot)
      (fun ⟨held, slot⟩ stepOk =>
        ⟨(mixes_upgradeNext stepOk).trans held,
          (upgradeFrame_upgradeNext stepOk).slot.trans slot⟩)
      ⟨rfl, rfl⟩ upgraded
    have epoch : getCurrentEpoch after.state = getCurrentEpoch advanced := by
      simp only [getCurrentEpoch, slot]
    rw [same]
    exact mixesKeptBut_advanceSlot advancedOk read fun equal =>
      apart _ later (UInt64.le_refl _) (epoch ▸ equal.symm)
  | @block _ blockState _ engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact mixesKeptBut_processBlock blockRun.processedOk read fun equal =>
      apart _ (UInt64.le_refl _) later equal.symm

/-- Steps of a chain write only mixes of an epoch between the epochs of the two ends. -/
private theorem mixes_of_chainSteps {first last : ForkedBeaconState preset}
    -- Any sequence of chain steps.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    -- Every ring slot untouched by intermediate epochs keeps its RANDAO mix.
    ∀ read : Epoch,
      (∀ written : Epoch, getCurrentEpoch first.state ≤ written →
        written ≤ getCurrentEpoch last.state →
          written % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
            read % preset.EPOCHS_PER_HISTORICAL_VECTOR) →
      readCircular last.state.randaoMixes.elements read =
        readCircular first.state.randaoMixes.elements read := by
  induction steps with
  | refl => intro _ _; rfl
  | tail before step ih =>
    intro read apart
    rw [mixes_of_chainStep step read fun written low high =>
        apart written (UInt64.le_trans (currentEpoch_le_of_chainSteps before) low) high,
      ih read fun written low high =>
        apart written low (UInt64.le_trans high step.currentEpoch_le)]

/-- Steps of a chain across forks across forks keep the count, the active set and the seed. -/
private theorem kept_of_chainSteps {base last : ForkedBeaconState preset} {epoch : Epoch}
    -- The preset looks at least one epoch ahead.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The requested epoch is at most one epoch after `base`.
    (near : epoch.toNat ≤ (getCurrentEpoch base.state).toNat + 1)
    -- A sequence of chain steps from `base` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) base last)
    -- The RANDAO ring has not overwritten the seed epoch by `last`.
    (recent : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- Both the active validator indices and the attester seed are preserved.
    getActiveValidatorIndicesChecked last.state epoch =
        getActiveValidatorIndicesChecked base.state epoch ∧
      getSeed last.state epoch DOMAIN_BEACON_ATTESTER =
        getSeed base.state epoch DOMAIN_BEACON_ATTESTER := by
  have fixed := le_activityFixedEpoch (state := base.state) maxLookahead near
  refine ⟨(activeKept_of_chainSteps steps).getActiveValidatorIndicesChecked_eq
    fixed, getSeed_eq_of_mix _ fun shifted reads =>
      mixes_of_chainSteps steps shifted fun written low high same => ?_⟩
  have lowLe := UInt64.le_iff_toNat_le.mp low
  have highLe := UInt64.le_iff_toNat_le.mp high
  have same := congrArg UInt64.toNat same
  rw [UInt64.toNat_mod, UInt64.toNat_mod] at same
  exact Nat.mod_ne_of_sub_lt (low := written.toNat) (high := shifted.toNat)
    (length := preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (by omega) (by omega) same.symm

/-- A search stops at the same place when each step gives the same value. -/
private theorem findSomeM_congr {α β ε : Type} {f g : α → Except ε (Option β)} :
    ∀ {items : List α}, (∀ item ∈ items, f item = g item) →
      items.findSomeM? f = items.findSomeM? g
  | [], _ => by simp
  | item :: rest, same => by
    simp only [List.findSomeM?_cons, same item List.mem_cons_self,
      findSomeM_congr fun other mem => same other (List.mem_cons_of_mem _ mem)]

/-- The duty of a validator depends only on the count, the active set and the seed. -/
private theorem assignment_eq {first last : ForkedBeaconState preset} {epoch : Epoch}
    -- Both states have the same committee count per slot.
    (count : getCommitteeCountPerSlot last.state epoch =
      getCommitteeCountPerSlot first.state epoch)
    -- Both states have the same committees at `epoch`.
    (committees : CommitteesKept epoch first.state last.state)
    -- Both states have the same active validator indices at `epoch`.
    (active : getActiveValidatorIndicesChecked last.state epoch =
      getActiveValidatorIndicesChecked first.state epoch)
    -- Both states have the same attester seed at `epoch`.
    (seed : getSeed last.state epoch DOMAIN_BEACON_ATTESTER =
      getSeed first.state epoch DOMAIN_BEACON_ATTESTER)
    -- The epoch is within one epoch of `first`.
    (firstNear : epoch.toNat ≤ (getCurrentEpoch first.state).toNat + 1)
    -- The epoch is within one epoch of `last`.
    (lastNear : epoch.toNat ≤ (getCurrentEpoch last.state).toNat + 1)
    -- Incrementing the current epoch of `first` does not overflow.
    (firstRoom : (getCurrentEpoch first.state).toNat + 1 < 2 ^ 64)
    -- Incrementing the current epoch of `last` does not overflow.
    (lastRoom : (getCurrentEpoch last.state).toNat + 1 < 2 ^ 64)
    (validator : ValidatorIndex) :
    -- The committee assignment of `validator` agrees on both states.
    getCommitteeAssignment last.state epoch validator =
      getCommitteeAssignment first.state epoch validator := by
  have next : ∀ {state : ForkedBeaconState preset},
      epoch.toNat ≤ (getCurrentEpoch state.state).toNat + 1 →
      (getCurrentEpoch state.state).toNat + 1 < 2 ^ 64 →
      Uint64.addChecked (getCurrentEpoch state.state) 1 = .ok (getCurrentEpoch state.state + 1) ∧
        epoch ≤ getCurrentEpoch state.state + 1 := by
    intro state near room
    have sum : (getCurrentEpoch state.state + 1).toNat =
        (getCurrentEpoch state.state).toNat + 1 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt room
    exact ⟨Uint64.addChecked_ok_iff.mpr ⟨room, sum⟩, UInt64.le_iff_toNat_le.mpr (by omega)⟩
  have positions : committeePositions last.state epoch =
      committeePositions first.state epoch := by
    unfold committeePositions
    rw [count]
  have shuffle : attesterShuffle last.state epoch = attesterShuffle first.state epoch := by
    unfold attesterShuffle
    rw [seed, active]
  obtain ⟨sumFirst, lowFirst⟩ := next firstNear firstRoom
  obtain ⟨sumLast, lowLast⟩ := next lastNear lastRoom
  unfold getCommitteeAssignment
  simp only [sumFirst, sumLast, lowFirst, lowLast, Except.mapError, bind, Except.bind, ↓reduceIte]
  rw [positions]
  cases listed : committeePositions first.state epoch with
  | error => rfl
  | ok found =>
    cases found with
    | nil => rfl
    | cons position rest =>
      simp only [shuffle, count]
      cases attesterShuffle first.state epoch with
      | ok => rfl
      | error =>
        refine findSomeM_congr fun item mem => ?_
        rw [committees item.1 item.2 (mem_committeePositions listed mem).1]

/-- The invariant and the fork of the schedule hold along a chain. -/
private theorem sound_of_chainSteps (ordered : config.ForkEpochsOrdered)
    {base last : ForkedBeaconState preset} (holds : Invariant base.state)
    (onTime : OnForkSchedule config base)
    (steps : Relation.ReflTransGen (ChainStep config checks) base last) :
    Invariant last.state ∧ OnForkSchedule config last := by
  induction steps with
  | refl => exact ⟨holds, onTime⟩
  | tail _ step ih =>
    cases step with
    | slot computed =>
      exact ⟨(advanceSlotAcross_invariant ih.1 computed).1, advanceSlotAcross_onForkSchedule
        ordered ih.2 computed⟩
    | block engine signed validateResult applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      refine ⟨(frame_processBlock blockRun.processedOk).invariant ih.1, ?_⟩
      have time := ih.2
      unfold OnForkSchedule at time ⊢
      change _ = config.consensusForkAtEpoch (computeEpochAtSlot preset blockRun.processed.slot)
      rw [processBlock_slot blockRun.processedOk]
      exact time

/-! ## The dependent root names the state that fixes the duties -/

/-- One more slot after some slots is a run of one slot more. -/
private theorem advanceSlotsAcross_snoc :
    ∀ {n : Nat} {u s t : ForkedBeaconState preset},
      advanceSlotsAcross config checks n u = .ok s → advanceSlotAcross config checks s = .ok t →
        advanceSlotsAcross config checks (n + 1) u = .ok t
  | 0, u, s, t, begun, one => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at begun
    subst begun
    simp only [advanceSlotsAcross]
    exact bind_ok_iff.mpr ⟨t, one, rfl⟩
  | n + 1, u, s, t, begun, one => by
    rw [advanceSlotsAcross] at begun
    obtain ⟨m, first, rest⟩ := bind_ok_iff.mp begun
    rw [advanceSlotsAcross]
    exact bind_ok_iff.mpr ⟨m, first, advanceSlotsAcross_snoc rest one⟩

/-- A state of a run hashes to the zero root. -/
def ZeroState (config : Config) (checks : SignatureChecks)
    (base last : ForkedBeaconState preset) : Prop :=
  ∃ u : ForkedBeaconState preset, Relation.ReflTransGen (ChainStep config checks) base u ∧
    Relation.ReflTransGen (ChainStep config checks) u last ∧
    SszType.hashTreeRoot u.state = .ok (Vector.replicate 32 0)

/-- The state after the latest block, and the empty slots since. -/
def Latest (config : Config) (checks : SignatureChecks)
    (base last : ForkedBeaconState preset) : Prop :=
  ∃ (u : ForkedBeaconState preset) (n : Nat),
    Relation.ReflTransGen (ChainStep config checks) base u ∧
    advanceSlotsAcross config checks n u = .ok last ∧
    u.state.slot.toNat + n = last.state.slot.toNat ∧
    u.state.latestBlockHeader.slot = u.state.slot ∧
    ((n = 0 ∧ last.state.latestBlockHeader.stateRoot = Vector.replicate 32 0) ∨
      ∃ r, SszType.hashTreeRoot u.state = .ok r ∧ r ≠ Vector.replicate 32 0 ∧
        last.state.latestBlockHeader = { u.state.latestBlockHeader with stateRoot := r })

/-- Each recorded root since the base names a state after a block, and the slots that follow it. -/
def Named (config : Config) (checks : SignatureChecks)
    (base last : ForkedBeaconState preset) : Prop :=
  ∀ (d : Slot) (root : Root), base.state.slot ≤ d →
    getBlockRootAtSlot last.state d = .ok root →
    ∃ (u z : ForkedBeaconState preset) (n : Nat) (r : Root),
      Relation.ReflTransGen (ChainStep config checks) base u ∧
      advanceSlotsAcross config checks n u = .ok z ∧
      u.state.latestBlockHeader.slot = u.state.slot ∧
      u.state.slot.toNat + n = d.toNat + 1 ∧ z.state.slot.toNat = d.toNat + 1 ∧
      Relation.ReflTransGen (ChainStep config checks) z last ∧
      SszType.hashTreeRoot u.state = .ok r ∧
      SszType.hashTreeRoot { u.state.latestBlockHeader with stateRoot := r } = .ok root

private theorem named_of_chainSteps {base last : ForkedBeaconState preset}
    (fresh : base.state.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (own : base.state.latestBlockHeader.slot = base.state.slot)
    (steps : Relation.ReflTransGen (ChainStep config checks) base last) :
    (Latest config checks base last ∧ Named config checks base last) ∨
      ZeroState config checks base last := by
  induction steps with
  | refl =>
    refine .inl ⟨⟨base, 0, .refl, rfl, rfl, own, .inl ⟨rfl, fresh⟩⟩, fun d root le read => ?_⟩
    exact absurd le (UInt64.not_le.mpr (getBlockRootAtSlot_read read).1)
  | @tail s t steps step ih =>
    rcases ih with ⟨latest, named⟩ | ⟨u, toU, fromU, zero⟩
    swap
    · exact .inr ⟨u, toU, fromU.tail step, zero⟩
    cases step with
    | slot computed =>
      have one := computed
      obtain ⟨moved, movedOk, upgraded⟩ := bind_ok_iff.mp computed
      have header := latestBlockHeader_processUpgrades upgraded
      have slotEq := processUpgrades_slot upgraded
      have rootsEq := processUpgrades_blockRoots upgraded
      have next := advanceSlot_slot movedOk
      have tSlot : t.state.slot.toNat = s.state.slot.toNat + 1 := by
        rw [slotEq]
        exact next
      obtain ⟨rs, hashed, filled⟩ := advanceSlot_latestBlockHeader movedOk
      obtain ⟨u, n, toU, slots, count, mine, shape⟩ := latest
      by_cases bad : rs = Vector.replicate 32 0
      · exact .inr ⟨s, steps, .single (.slot one), bad ▸ hashed⟩
      have full : ∃ (u : ForkedBeaconState preset) (n : Nat) (r : Root),
          Relation.ReflTransGen (ChainStep config checks) base u ∧
          advanceSlotsAcross config checks n u = .ok t ∧
          u.state.slot.toNat + n = t.state.slot.toNat ∧
          u.state.latestBlockHeader.slot = u.state.slot ∧
          SszType.hashTreeRoot u.state = .ok r ∧ r ≠ Vector.replicate 32 0 ∧
          t.state.latestBlockHeader = { u.state.latestBlockHeader with stateRoot := r } := by
        rcases shape with ⟨rfl, empty⟩ | ⟨r, rOk, nonzero, headerEq⟩
        · refine ⟨s, 1, rs, steps, advanceSlotsAcross_snoc rfl one, tSlot.symm, ?_, hashed, bad, ?_⟩
          · cases slots
            exact mine
          · rw [header, filled, ite_eq_left empty]
        · refine ⟨u, n + 1, r, toU, advanceSlotsAcross_snoc slots one, by omega, mine, rOk, nonzero,
            ?_⟩
          have kept : ¬ s.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
            rw [headerEq]
            exact nonzero
          rw [header, filled, ite_eq_right kept, headerEq]
      obtain ⟨u, n, r, toU, slots, count, mine, rOk, nonzero, headerEq⟩ := full
      refine .inl ⟨⟨u, n, toU, slots, count, mine, .inr ⟨r, rOk, nonzero, headerEq⟩⟩, ?_⟩
      intro d root le read
      rw [getBlockRootAtSlot_congr slotEq rootsEq] at read
      rcases getBlockRootAtSlot_advanceSlot_cases movedOk read with ⟨-, old⟩ | ⟨same, rooted⟩
      · obtain ⟨u, z, n, r, a, b, own, c, zs, zt, rest⟩ := named d root le old
        exact ⟨u, z, n, r, a, b, own, c, zs, zt.tail (.slot one), rest⟩
      · refine ⟨u, t, n, r, toU, slots, mine, by rw [same]; omega, by rw [same]; exact tSlot,
          .refl, rOk, ?_⟩
        rw [← headerEq, header]
        exact rooted
    | @block fork pre post engine signed validateResult applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      obtain ⟨atSlot, -, -⟩ := processBlock_parentRoot blockRun.processedOk
      obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock blockRun.processedOk
      have slotEq := processBlock_slot blockRun.processedOk
      have rootsEq := processBlock_blockRoots blockRun.processedOk
      refine .inl ⟨⟨_, 0, steps.tail (.block engine signed validateResult applied), rfl, rfl,
        by rw [header]; exact atSlot.trans slotEq.symm, .inl ⟨rfl, by rw [header]⟩⟩, ?_⟩
      intro d root le read
      rw [getBlockRootAtSlot_congr slotEq rootsEq] at read
      obtain ⟨u, z, n, r, a, b, own, c, zs, zt, rest⟩ := named d root le read
      exact ⟨u, z, n, r, a, b, own, c, zs, zt.tail (.block engine signed validateResult applied),
        rest⟩

/-- An answer with attester duties: the state holds the seed, and the parts of the answer. -/
private theorem answer_parts {fork : Fork} {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {genesisRoot : Root} {answer : ApiEnvelope}
    -- The attester duties response succeeds.
    (ok : dutiesResponse config state .attester epoch indices genesisRoot = .ok answer) :
    -- The envelope holds the duties, the dependent root, and the epoch bounds.
    ∃ duties root, indices.mapM (attesterDuty state epoch) = .ok duties ∧
      dependentRoot state 1 epoch genesisRoot = .ok root ∧
      answer = { dependentRoot := some root,
                 data := .arr ((duties.filterMap id).map AttesterDuty.toJson).toArray } ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 ∧
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  simp only [dutiesResponse] at ok
  obtain ⟨duties, dutiesOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨root, rootOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  unfold attesterDuties at dutiesOk
  by_cases none : indices.isEmpty
  · simp [none, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at dutiesOk
  simp only [none, Bool.false_eq_true, ↓reduceIte] at dutiesOk
  obtain ⟨_, checked, dutiesOk⟩ := bind_ok_iff.mp dutiesOk
  obtain ⟨found, foundOk, dutiesOk⟩ := bind_ok_iff.mp dutiesOk
  simp only [pure, Except.pure, Except.ok.injEq] at dutiesOk
  refine ⟨found, root, foundOk, rootOk, by rw [← ok, ← dutiesOk], ?_⟩
  unfold checkDutyEpoch at checked
  by_cases near : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1
  swap
  · simp [near, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
  by_cases recent : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  · exact ⟨near, recent⟩
  · simp [near, recent, throw, throwThe, MonadExceptOf.throw] at checked

/-- Past the first two epochs, the dependent root is the block root of the slot before an epoch. -/
private theorem dependentRoot_read {fork : Fork} {state : BeaconState preset fork} {epoch : Epoch}
    {genesisRoot root : Root} (late : 2 ≤ epoch.toNat) (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (ok : dependentRoot state 1 epoch genesisRoot = .ok root) :
    ∃ d : Slot, d.toNat + 1 = (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat ∧
      getBlockRootAtSlot state d = .ok root := by
  unfold dependentRoot at ok
  rw [ite_eq_right (by omega : ¬ epoch.toNat < 1)] at ok
  obtain ⟨start, startOk, ok⟩ := bind_ok_iff.mp ok
  have value := (computeStartSlotAtEpoch_ok_iff.mp (mapError_ok_iff.mp startOk)).2
  have before : (epoch - (1 : Nat).toUInt64).toNat = epoch.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · rw [UInt64.le_iff_toNat_le]
      change 1 ≤ epoch.toNat
      omega
  rw [before] at value
  have positive : 0 < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_pos (by omega) slots
  have nonzero : ¬ start = 0 := by
    intro zero
    rw [zero] at value
    change 0 = _ at value
    omega
  rw [ite_eq_right nonzero] at ok
  refine ⟨start - 1, ?_, mapError_ok_iff.mp ok⟩
  rw [UInt64.toNat_sub_of_le]
  · change start.toNat - 1 + 1 = _
    omega
  · rw [UInt64.le_iff_toNat_le]
    change 1 ≤ start.toNat
    omega

/-- A member of a committee is a validator of the registry. -/
private theorem registered_of_mem {fork : Fork} {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {committee : Array ValidatorIndex} {validator : ValidatorIndex}
    (found : getBeaconCommittee state slot index = .ok committee)
    (member : validator ∈ committee) :
    ∃ v, state.validators.data[validator.toNat]? = some v := by
  have parts := getBeaconCommittee_eq_ok_iff.mp found
  have checked := parts.1
  obtain ⟨seed, -, -, -, computed⟩ := parts.2.2
  have active := mem_of_computeCommittee computed member
  obtain ⟨v, held, -⟩ :=
    (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp (by simpa using active)
  exact ⟨v, held⟩

/-- Two states reached from one common ancestor produce identical attester duty lists. -/
private theorem same_answers {z s t : ForkedBeaconState preset} {epoch : Epoch}
    {indices : List ValidatorIndex} {xs ys : List (Option AttesterDuty)}
    -- Each epoch has at least two slots.
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The requested epoch is at most one epoch after `z`.
    (near : epoch.toNat ≤ (getCurrentEpoch z.state).toNat + 1)
    -- Chain steps lead from `z` to `s`.
    (toS : Relation.ReflTransGen (ChainStep config checks) z s)
    -- The RANDAO ring has not overwritten the seed epoch by `s`.
    (sRecent : (getCurrentEpoch s.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Chain steps lead from `z` to `t`.
    (toT : Relation.ReflTransGen (ChainStep config checks) z t)
    -- The RANDAO ring has not overwritten the seed epoch by `t`.
    (tRecent : (getCurrentEpoch t.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Attester duties succeed on `s`.
    (left : indices.mapM (attesterDuty s.state epoch) = .ok xs)
    -- Attester duties succeed on `t`.
    (right : indices.mapM (attesterDuty t.state epoch) = .ok ys) :
    -- Both lists of attester duties are equal.
    xs = ys := by
  have room : ∀ {x : ForkedBeaconState preset}, (getCurrentEpoch x.state).toNat + 1 < 2 ^ 64 := by
    intro x
    rw [getCurrentEpoch_toNat]
    have := x.state.slot.toNat_lt
    have := Nat.div_le_div_left slots (by decide : 0 < 2) (a := x.state.slot.toNat)
    omega
  obtain ⟨sActive, sSeed⟩ :=
    kept_of_chainSteps minLookahead maxLookahead near toS sRecent
  obtain ⟨tActive, tSeed⟩ :=
    kept_of_chainSteps minLookahead maxLookahead near toT tRecent
  have sLater := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toS)
  have tLater := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toT)
  have fixed := le_activityFixedEpoch (state := z.state) maxLookahead near
  have sCount := getCommitteeCountPerSlot_eq_of_chainSteps fixed .refl toS
  have tCount := getCommitteeCountPerSlot_eq_of_chainSteps fixed .refl toT
  have sCommittees : CommitteesKept epoch z.state s.state :=
    .of_seed sActive sSeed
  have tCommittees : CommitteesKept epoch z.state t.state :=
    .of_seed tActive tSeed
  have sAssigned := assignment_eq sCount sCommittees sActive sSeed near (by omega) room room
  have tAssigned := assignment_eq tCount tCommittees tActive tSeed near (by omega) room room
  have sKeys := (validatorKeys_prefix_and_distinct_of_chainSteps toS).1
  have tKeys := (validatorKeys_prefix_and_distinct_of_chainSteps toT).1
  have each : ∀ (index : ValidatorIndex) (a b : Option AttesterDuty),
      attesterDuty s.state epoch index = .ok a →
      attesterDuty t.state epoch index = .ok b → a = b := by
    intro index a b aOk bOk
    unfold attesterDuty at aOk bOk
    obtain ⟨v, vOk, aOk⟩ := bind_ok_iff.mp aOk
    obtain ⟨w, wOk, bOk⟩ := bind_ok_iff.mp bOk
    rw [sAssigned] at aOk
    rw [tAssigned] at bOk
    cases found : getCommitteeAssignment z.state epoch index with
    | error e => simp [found, Except.mapError, bind, Except.bind] at aOk
    | ok assignment =>
    cases assignment with
    | none =>
      simp only [found, Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at aOk bOk
      rw [← aOk, ← bOk]
    | some duty =>
      obtain ⟨committee, committeeIndex, slot⟩ := duty
      simp only [found, Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at aOk bOk
      obtain ⟨-, -, committeeOk, member⟩ := getCommitteeAssignment_sound found
      obtain ⟨old, oldFound⟩ := registered_of_mem committeeOk member
      obtain ⟨v', vFound, vKey⟩ := validators_getElem?_of_validatorKeys_prefix sKeys oldFound
      obtain ⟨w', wFound, wKey⟩ := validators_getElem?_of_validatorKeys_prefix tKeys oldFound
      have vRead := getValidator_eq_ok_iff.mp (mapError_ok_iff.mp vOk)
      have wRead := getValidator_eq_ok_iff.mp (mapError_ok_iff.mp wOk)
      cases vRead.symm.trans vFound
      cases wRead.symm.trans wFound
      rw [← aOk, ← bOk, vKey, wKey, sCount, tCount]
  clear sAssigned tAssigned
  induction indices generalizing xs ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at left right
    rw [← left, ← right]
  | cons i rest ih =>
    rw [List.mapM_cons] at left right
    obtain ⟨a, aOk, left⟩ := bind_ok_iff.mp left
    obtain ⟨as, asOk, left⟩ := bind_ok_iff.mp left
    obtain ⟨b, bOk, right⟩ := bind_ok_iff.mp right
    obtain ⟨bs, bsOk, right⟩ := bind_ok_iff.mp right
    simp only [pure, Except.pure, Except.ok.injEq] at left right
    rw [← left, ← right, each i a b aOk bOk, ih asOk bsOk]

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat] [NeZero preset.PTC_SIZE.toNat]
  [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
  [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero (2 * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)]

/-- Two states of one fork with one root are equal, or their hash inputs collide. -/
private theorem state_binding {fork : Fork} {left right : BeaconState preset fork}
    {root : Root}
    -- The first state hashes to `root`.
    (leftRoot : SszType.hashTreeRoot left = .ok root)
    -- The second state hashes to `root`.
    (rightRoot : SszType.hashTreeRoot right = .ok root) :
    -- The states are equal, or two of their hashed inputs collide under SHA-256.
    left = right ∨ ∃ x y,
      x ∈ valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue left) ∧
      y ∈ valueMessages (SszType.desc (BeaconState preset fork)) (SszType.toValue right) ∧
      MessageCollision x y := by
  rcases SszType.hashTreeRoot_binding (SszType.sized_of_hashTreeRoot leftRoot)
      (SszType.sized_of_hashTreeRoot rightRoot) leftRoot rightRoot with same | collision
  · exact .inl same
  · obtain ⟨leftTree, rightTree, leftOk, rightOk, x, y, -, xIn, yIn, collided⟩ := collision
    exact .inr ⟨x, y, by rwa [valueMessages_of_valueTree leftOk],
      by rwa [valueMessages_of_valueTree rightOk], collided⟩

/-- Two servers that give the same dependent root give the same attester duties. -/
theorem dutiesResponse_attester_eq_of_dependentRoot_eq
    {base₁ base₂ state₁ state₂ : ForkedBeaconState preset} {epoch : Epoch}
    {indices : List ValidatorIndex} {genesisRoot₁ genesisRoot₂ : Root}
    {answer₁ answer₂ : ApiEnvelope}
    -- Each epoch has at least two slots.
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The first starting state has a zero latest header state root.
    (fresh₁ : base₁.state.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The second starting state has a zero latest header state root.
    (fresh₂ : base₂.state.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The first starting state's latest block header is at its own slot.
    (own₁ : base₁.state.latestBlockHeader.slot = base₁.state.slot)
    -- The second starting state's latest block header is at its own slot.
    (own₂ : base₂.state.latestBlockHeader.slot = base₂.state.slot)
    -- Each starting state keeps the transition invariant.
    (holds₁ : Invariant base₁.state) (holds₂ : Invariant base₂.state)
    -- The fork activation epochs are ordered.
    (ordered : config.ForkEpochsOrdered)
    -- The first starting state sits at the scheduled fork of its epoch.
    (onTime₁ : OnForkSchedule config base₁)
    -- The second starting state sits at the scheduled fork of its epoch.
    (onTime₂ : OnForkSchedule config base₂)
    -- Chain steps lead from `base₁` to `state₁`.
    (steps₁ : Relation.ReflTransGen (ChainStep config checks) base₁ state₁)
    -- Chain steps lead from `base₂` to `state₂`.
    (steps₂ : Relation.ReflTransGen (ChainStep config checks) base₂ state₂)
    -- The requested epoch is at least 2.
    (late : 2 ≤ epoch.toNat)
    -- The first starting state precedes `epoch - 1`.
    (start₁ : base₁.state.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- The second starting state precedes `epoch - 1`.
    (start₂ : base₂.state.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- The first server answers the attester duties request.
    (ok₁ : dutiesResponse config state₁.state .attester epoch indices genesisRoot₁ = .ok answer₁)
    -- The second server answers the same attester duties request.
    (ok₂ : dutiesResponse config state₂.state .attester epoch indices genesisRoot₂ = .ok answer₂)
    -- The two answers carry the same dependent root.
    (same : answer₁.dependentRoot = answer₂.dependentRoot) :
    -- Then the two answers are equal, duties included.
    answer₁ = answer₂ ∨
    -- Or the hash is broken: two different 64-byte inputs with one SHA-256 digest.
    (∃ (seen₁ seen₂ : ForkedBeaconState preset) (hash₁ hash₂ : Root) (x y : Bytes),
      MessageCollision x y ∧
      -- The servers passed through a state each, and both are hashed under the dependent root.
      Relation.ReflTransGen (ChainStep config checks) base₁ seen₁ ∧
      Relation.ReflTransGen (ChainStep config checks) seen₁ state₁ ∧
      Relation.ReflTransGen (ChainStep config checks) base₂ seen₂ ∧
      Relation.ReflTransGen (ChainStep config checks) seen₂ state₂ ∧
      SszType.hashTreeRoot seen₁.state = .ok hash₁ ∧
      SszType.hashTreeRoot seen₂.state = .ok hash₂ ∧
      (SszType.hashTreeRoot { seen₁.state.latestBlockHeader with stateRoot := hash₁ }).toOption =
        answer₁.dependentRoot ∧
      (SszType.hashTreeRoot { seen₂.state.latestBlockHeader with stateRoot := hash₂ }).toOption =
        answer₂.dependentRoot ∧
      -- The two inputs are hashed for the roots of these two headers, or of these two states.
      ((x ∈ valueMessages (SszType.desc BeaconBlockHeader)
            (SszType.toValue { seen₁.state.latestBlockHeader with stateRoot := hash₁ }) ∧
          y ∈ valueMessages (SszType.desc BeaconBlockHeader)
            (SszType.toValue { seen₂.state.latestBlockHeader with stateRoot := hash₂ })) ∨
        (x ∈ valueMessages (SszType.desc (BeaconState preset seen₁.fork))
            (SszType.toValue seen₁.state) ∧
          y ∈ valueMessages (SszType.desc (BeaconState preset seen₂.fork))
            (SszType.toValue seen₂.state)))) ∨
    -- Or one of the servers passed through a state that hashes to 32 zero bytes.
    ∃ seen : ForkedBeaconState preset,
      ((Relation.ReflTransGen (ChainStep config checks) base₁ seen ∧
          Relation.ReflTransGen (ChainStep config checks) seen state₁) ∨
        (Relation.ReflTransGen (ChainStep config checks) base₂ seen ∧
          Relation.ReflTransGen (ChainStep config checks) seen state₂)) ∧
      SszType.hashTreeRoot seen.state = .ok (Vector.replicate 32 0) := by
  rcases named_of_chainSteps fresh₁ own₁ steps₁ with ⟨-, named₁⟩ | ⟨u, a, b, zero⟩
  swap
  · exact .inr (.inr ⟨u, .inl ⟨a, b⟩, zero⟩)
  rcases named_of_chainSteps fresh₂ own₂ steps₂ with ⟨-, named₂⟩ | ⟨u, a, b, zero⟩
  swap
  · exact .inr (.inr ⟨u, .inr ⟨a, b⟩, zero⟩)
  obtain ⟨xs, root, xsOk, rootOk₁, rfl, near₁, recent₁⟩ := answer_parts ok₁
  obtain ⟨ys, root₂, ysOk, rootOk₂, rfl, near₂, recent₂⟩ := answer_parts ok₂
  cases Option.some.inj same
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
  obtain ⟨d, dEq, read₁⟩ := dependentRoot_read late positive rootOk₁
  obtain ⟨d₂, dEq₂, read₂⟩ := dependentRoot_read late positive rootOk₂
  obtain rfl : d₂ = d := UInt64.toNat_inj.mp (by omega)
  obtain ⟨u, z, n, r, toU, slotsU, ownU, sumU, zSlot, zTo, rU, rootU⟩ :=
    named₁ d₂ root (UInt64.le_iff_toNat_le.mpr (by omega)) read₁
  obtain ⟨v, y, m, q, toV, slotsV, ownV, sumV, ySlot, yTo, rV, rootV⟩ :=
    named₂ d₂ root (UInt64.le_iff_toNat_le.mpr (by omega)) read₂
  have toLeft := (advanceSlotsAcross_chainSteps slotsU).trans zTo
  have toRight := (advanceSlotsAcross_chainSteps slotsV).trans yTo
  rcases SszType.hashTreeRoot_binding (BeaconBlockHeader.commitmentSized _)
      (BeaconBlockHeader.commitmentSized _) rootU rootV with sameHeader | collision
  swap
  · obtain ⟨leftTree, rightTree, leftOk, rightOk, x, y, -, xIn, yIn, collided⟩ := collision
    exact .inr (.inl ⟨u, v, r, q, x, y, collided, toU, toLeft, toV, toRight, rU, rV,
      by rw [rootU]; rfl, by rw [rootV]; rfl, .inl ⟨by rwa [valueMessages_of_valueTree leftOk],
        by rwa [valueMessages_of_valueTree rightOk]⟩⟩)
  obtain ⟨uHolds, uTime⟩ := sound_of_chainSteps ordered holds₁ onTime₁ toU
  obtain ⟨vHolds, vTime⟩ := sound_of_chainSteps ordered holds₂ onTime₂ toV
  have sameSlot : u.state.slot = v.state.slot := by
    have inside := congrArg (fun header : BeaconBlockHeader => header.slot) sameHeader
    exact ownU.symm.trans (Eq.trans inside ownV)
  have sameHash : r = q := congrArg BeaconBlockHeader.stateRoot sameHeader
  have sameFork : u.fork = v.fork := by
    unfold OnForkSchedule at uTime vTime
    rw [uTime, vTime, sameSlot]
  obtain ⟨uFork, u⟩ := u
  obtain ⟨vFork, v⟩ := v
  cases sameFork
  subst sameHash
  rcases state_binding rU rV with equal | ⟨x, y, xIn, yIn, collided⟩
  swap
  · exact .inr (.inl ⟨⟨uFork, u⟩, ⟨uFork, v⟩, r, r, x, y, collided, toU, toLeft, toV, toRight,
      rU, rV, by rw [rootU]; rfl, by rw [rootV]; rfl, .inr ⟨xIn, yIn⟩⟩)
  subst equal
  obtain rfl : m = n := by
    dsimp only at sumU sumV
    omega
  cases slotsU.symm.trans slotsV
  have near : epoch.toNat ≤ (getCurrentEpoch z.state).toNat + 1 := by
    rw [getCurrentEpoch_toNat, zSlot, dEq, Nat.mul_div_cancel _ positive]
    omega
  rw [same_answers slots minLookahead maxLookahead near zTo recent₁ yTo recent₂
    xsOk ysOk]
  exact .inl rfl

end EthLib.Consensus.BeaconApi

