module

public import EthLib.Consensus.Proofs.PaymentWeight
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.FfgFreshVotes
public import Mathlib.Order.Lattice.Nat
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: slashable stake from EIP-7732 payment weight gains at conflicting roots

Two runs from one state can record different roots at slots of its epoch.

Large enough payment weight gains of both roots force some committee members to vote for both.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open EthLib.Base EthLib.Consensus EthLib.Consensus.Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {common reached : BeaconState preset fork} {slot : Slot} {root : Root}

/-- The least stake on the common state of members that two payment gains force onto both sides.

Each side covers its gain with members weighed by their larger balance at the start or its end. -/
noncomputable def paymentWeightConflictPrice (common leftEnd rightEnd : BeaconState preset fork)
    (committee : Finset ValidatorIndex) (slot : Slot) : Nat :=
  let initial := fun member : ValidatorIndex => effectiveAt ⟨fork, common⟩ member.toNat
  let leftWeight := fun member => max (initial member) (effectiveAt ⟨fork, leftEnd⟩ member.toNat)
  let rightWeight := fun member => max (initial member) (effectiveAt ⟨fork, rightEnd⟩ member.toNat)
  let before := (ForkedBeaconState.mk fork common).slotPaymentWeight slot
  let leftGain := (ForkedBeaconState.mk fork leftEnd).slotPaymentWeight slot - before
  let rightGain := (ForkedBeaconState.mk fork rightEnd).slotPaymentWeight slot - before
  -- The value is zero when no members cover the gains; two runs to the ends always give some.
  sInf {price : Nat | ∃ leftVoters rightVoters : Finset ValidatorIndex,
    leftVoters ⊆ committee ∧ rightVoters ⊆ committee ∧
    leftGain ≤ stake leftWeight leftVoters ∧ rightGain ≤ stake rightWeight rightVoters ∧
    price = stake initial (leftVoters ∩ rightVoters)}

/-- From slot zero, the first slot advance already records any root a later state has at slot 0. -/
private theorem advanceSlotAcross_getBlockRootAtSlot_zero {last : ForkedBeaconState preset}
    -- The common state is at slot zero.
    (start : ¬ 0 < common.slot)
    -- A chain of steps reaches `last` from the common state.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, common⟩ last)
    -- The state reached records `root` at slot zero.
    (read : getBlockRootAtSlot last.state 0 = .ok root) :
    -- The first slot advance succeeds and already records `root` at slot zero.
    ∃ advanced, advanceSlotAcross config checks ⟨fork, common⟩ = .ok advanced ∧
      getBlockRootAtSlot advanced.state 0 = .ok root := by
  rcases steps.cases_head with rfl | ⟨advanced, step, tail⟩
  · exact (start (getBlockRootAtSlot_read read).1).elim
  cases step with
  | slot computed =>
    exact ⟨_, computed, getBlockRootAtSlot_of_chainSteps tail (UInt64.lt_iff_toNat_lt.mpr
      ((advanceSlotAcross_cases computed).1.symm ▸ Nat.succ_pos _)) read⟩
  | block _ _ _ applied =>
    -- A block cannot be processed at slot zero.
    obtain ⟨blockRun, -⟩ := applySignedBlock_steps applied
    obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot blockRun.processedOk
    rw [atSlot] at newer
    exact (start (UInt64.lt_of_le_of_lt UInt64.zero_le newer)).elim

/-- Distinct slots of the current epoch have disjoint committee member sets. -/
private theorem pairwiseDisjoint_slotCommitteeMembers
    -- Slots and their committee members on the common state.
    (slots : Finset Slot) (members : Slot → Array ValidatorIndex)
    -- Every slot lies in the current epoch of the common state.
    (epochs : ∀ slot ∈ slots, computeEpochAtSlot preset slot = getCurrentEpoch common)
    -- Each slot has committee members `members slot` on the common state.
    (reads : ∀ slot ∈ slots, slotCommitteeMembers common slot = .ok (members slot)) :
    -- The member sets of the slots are pairwise disjoint.
    (slots : Set Slot).PairwiseDisjoint (fun slot => (members slot).toList.toFinset) := by
  intro s hs t ht ne
  apply Finset.disjoint_left.mpr
  intro j left right
  obtain ⟨a, ha, _, ra, ma⟩ := (mem_slotCommitteeMembers (reads s hs)).mp
    (Array.mem_toList_iff.mp (List.mem_toFinset.mp left))
  obtain ⟨b, hb, _, rb, mb⟩ := (mem_slotCommitteeMembers (reads t ht)).mp
    (Array.mem_toList_iff.mp (List.mem_toFinset.mp right))
  have sorted := sorted_of_getActiveValidatorIndicesChecked_ok
    (getActiveValidatorIndicesChecked_of_getBeaconCommittee ra)
  obtain ⟨_, _, _, sa, pa, ca, cutA⟩ := getBeaconCommittee_ok ra
  obtain ⟨_, _, _, sb, pb, cb, cutB⟩ := getBeaconCommittee_ok rb
  have epoch := (epochs s hs).trans (epochs t ht).symm
  rw [← epoch] at sb pb cb cutB hb
  rw [sa, Except.ok.injEq] at sb
  subst sb
  rw [UInt64.toNat_inj.mp (cb.trans ca.symm)] at cutB
  have eq := congrArg UInt64.toNat (index_eq_of_mem_computeCommittee
    (by simpa [List.Nodup] using sorted.imp UInt64.ne_of_lt)
    (by simpa using length_getActiveValidatorIndices_lt_of_getBeaconCommittee ra) cutA cutB ma mb)
  have la := UInt64.lt_iff_toNat_lt.mp (Uint64.toUInt64_lt_of_lt ha)
  have lb := UInt64.lt_iff_toNat_lt.mp (Uint64.toUInt64_lt_of_lt hb)
  -- Dividing the committee number by the count per slot recovers the slot within the epoch.
  have rem := congrArg (· / (getCommitteeCountPerSlot common (computeEpochAtSlot preset s)).toNat)
    eq
  simp only [pa, pb, Nat.mul_comm _ (getCommitteeCountPerSlot _ _).toNat,
    Nat.mul_add_div (Nat.zero_lt_of_lt la), Nat.div_eq_of_lt la, Nat.div_eq_of_lt lb,
    Nat.add_zero, UInt64.toNat_mod] at rem
  have div := congrArg UInt64.toNat epoch
  simp only [computeEpochAtSlot, UInt64.toNat_div] at div
  refine ne (UInt64.toNat_inj.mp ?_)
  rw [← Nat.div_add_mod s.toNat preset.SLOTS_PER_EPOCH.toNat,
    ← Nat.div_add_mod t.toNat preset.SLOTS_PER_EPOCH.toNat, div, rem]

/-- Committee members that vote for the recorded root cover the payment weight gain of a run. -/
private theorem exists_voters_cover_slotPaymentWeight {members : Array ValidatorIndex}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A run goes from the common state to `reached`.
    (run : Run config checks ⟨fork, common⟩ ⟨fork, reached⟩)
    -- The slot is not zero, where every vote is same-slot.
    (nonzero : slot ≠ 0)
    -- The slot lies in the current epoch of the common state.
    (epoch : computeEpochAtSlot preset slot = getCurrentEpoch common)
    -- The slot has committee members `members` on the common state.
    (lookup : slotCommitteeMembers common slot = .ok members)
    -- The state reached records `root` at the slot.
    (recorded : getBlockRootAtSlot reached slot = .ok root) :
    -- Some committee members, each voting for `root` in that epoch, cover the gain.
    ∃ voters : Finset ValidatorIndex, voters ⊆ members.toList.toFinset ∧
      (ForkedBeaconState.mk fork reached).slotPaymentWeight slot -
          (ForkedBeaconState.mk fork common).slotPaymentWeight slot ≤
        stake (fun member => max (effectiveAt ⟨fork, common⟩ member.toNat)
          (effectiveAt ⟨fork, reached⟩ member.toNat)) voters ∧
      ∀ member ∈ voters, ∃ data, (member, data) ∈ run.votes ∧
        data.target.epoch = getCurrentEpoch common ∧ data.beaconBlockRoot = root := by
  -- Before Gloas or after expiry, no voter is needed on this side.
  by_cases zero : (ForkedBeaconState.mk fork reached).slotPaymentWeight slot = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [zero], by simp⟩
  obtain ⟨gloas, next⟩ : .glamsterdam ≤ fork ∧
      (getCurrentEpoch reached).toNat ≤ (getCurrentEpoch common).toNat + 1 := by
    simp only [ForkedBeaconState.slotPaymentWeight, slotPaymentPosition, epoch] at zero
    split_ifs at zero with gloas current previous
    · exact ⟨gloas, current ▸ Nat.le_succ _⟩
    · rw [previous, getPreviousEpoch_toNat]
      exact ⟨gloas, by omega⟩
    · contradiction
    · contradiction
  obtain ⟨voters, balance, sources, enough⟩ := run.slotPaymentWeight_le slot apart
  have facts (member) (inVoters : member ∈ voters) : member ∈ members ∧
      balance member ≤ max (effectiveAt ⟨fork, common⟩ member.toNat)
        (effectiveAt ⟨fork, reached⟩ member.toNat) ∧
      ∃ data, (member, data) ∈ run.votes ∧
        data.target.epoch = getCurrentEpoch common ∧ data.beaconBlockRoot = root := by
    obtain ⟨⟨stepFork, before⟩, after, step, contained, data, validator, cast, atSlot, sameSlot,
      found, valued⟩ := sources member inVoters
    obtain ⟨pre, post, -⟩ := run.contains_split step contained
    have tail := (Run.nil.snoc step).append post
    have sameFork : stepFork = fork := Fork.ctorIdx_injective
      (Nat.le_antisymm (fork_le_of_chainSteps tail.chainSteps) (run.fork_le_of_contains contained))
    subst stepFork
    simp only [isAttestationSameSlot, atSlot, nonzero, ↓reduceIte, bind_ok_iff] at sameSlot
    obtain ⟨_, head, _, _, rootCheck⟩ := sameSlot
    simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, beq_iff_eq] at rootCheck
    have rootKept :=
      getBlockRootAtSlot_of_chainSteps tail.chainSteps (getBlockRootAtSlot_read head).1 recorded
    have voted : (member, data) ∈ run.votes := ⟨_, after, step, contained, cast⟩
    rw [← atSlot] at epoch lookup
    have value : balance member = effectiveAt ⟨fork, before⟩ member.toNat := by
      simp [valued, effectiveAt, found]
    rw [value]
    have low := currentEpoch_le_of_chainSteps pre.chainSteps
    have lo := UInt64.le_iff_toNat_le.mp low
    have hi := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
    dsimp only at lo hi
    obtain ⟨kept, count⟩ := (RunKept.of_chainSteps pre.chainSteps).committees_count
      (by omega) (getCurrentEpoch_le_activityFixedEpoch common) (by omega)
    cases step with
    | slot _ => exact False.elim cast
    | block _ _ _ applied =>
      -- Recover the checked committee index from the block's attestation loop.
      obtain ⟨attestation, included, dataEq, indices, indicesOk, inIndices⟩ := cast
      change data = attestation.data at dataEq
      subst data
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      obtain ⟨_, _, _, _, start, proposers, slashings, fold, _⟩ :=
        processBlock_folds blockRun.processedOk
      obtain ⟨_, _, _, _, _, early, done⟩ :=
        foldlM_ok_of_mem (Array.mem_toList_iff.mpr included) fold
      have active := (kept_attestationsPrefix start proposers slashings early).2.1
      rw [processAttestation_of_altair (Nat.le_trans (by simp [Fork.ctorIdx]) gloas)] at done
      obtain ⟨attested, -⟩ := processAttestationAltair_steps done
      obtain ⟨index, group, named, committeeOk, sits⟩ :=
        exists_mem_getBeaconCommittee_of_getAttestingIndices indicesOk inIndices
      have lt :=
        lt_getCommitteeCountPerSlot_of_checkAttestationCommittees attested.committeesOk named
      have fixed := UInt64.le_trans low (getCurrentEpoch_le_activityFixedEpoch before)
      rw [attested.slotEpochOk, epoch, active.getCommitteeCountPerSlot_eq fixed, count] at lt
      rw [kept _ _ epoch] at committeeOk
      refine ⟨(mem_slotCommitteeMembers lookup).mpr ?_, ?_, attestation.data, voted,
        attested.slotEpochOk.trans epoch,
        rootCheck.1.trans (Except.ok.inj (head.symm.trans rootKept))⟩
      · exact ⟨index.toNat, by simpa [epoch] using UInt64.lt_iff_toNat_lt.mp lt,
          group, by simpa, sits⟩
      · have inside := lt_size_of_mem_getActiveValidatorIndices
          (mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk sits)
        -- Either the prefix or the suffix stays in one epoch and keeps the balance.
        by_cases sameEpoch : getCurrentEpoch before = getCurrentEpoch common
        · exact (pre.effectiveAt_le_of_same_epoch sameEpoch _ inside).trans (le_max_left _ _)
        · have differ := mt UInt64.toNat_inj.mp sameEpoch
          have endEpoch : getCurrentEpoch reached = getCurrentEpoch before :=
            UInt64.toNat_inj.mp (by omega)
          have eq := tail.effectiveKept_of_same_epoch endEpoch member.toNat
            (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))
          exact le_trans (le_of_eq eq.symm) (le_max_right _ _)
  refine ⟨voters, fun member inVoters =>
    List.mem_toFinset.mpr (Array.mem_toList_iff.mpr (facts member inVoters).1), ?_,
    fun member inVoters => (facts member inVoters).2.2⟩
  exact le_trans (Nat.sub_le_iff_le_add'.mpr enough)
    (Finset.sum_le_sum fun member inVoters => (facts member inVoters).2.1)

/-- Each conflicting slot has covering committee voters whose common members vote twice. -/
private theorem exists_slashable_voters {leftEnd rightEnd : BeaconState preset fork}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The left run goes from the common state to `leftEnd`.
    (left : Run config checks ⟨fork, common⟩ ⟨fork, leftEnd⟩)
    -- The right run goes from the common state to `rightEnd`.
    (right : Run config checks ⟨fork, common⟩ ⟨fork, rightEnd⟩)
    -- The slot lies in the current epoch of the common state.
    (epoch : computeEpochAtSlot preset slot = getCurrentEpoch common)
    -- The slot has committee members `members` on the common state.
    {members : Array ValidatorIndex} (lookup : slotCommitteeMembers common slot = .ok members)
    -- The two ends record different roots at the slot.
    (conflict : ∃ leftRoot rightRoot, getBlockRootAtSlot leftEnd slot = .ok leftRoot ∧
      getBlockRootAtSlot rightEnd slot = .ok rightRoot ∧ leftRoot ≠ rightRoot) :
    -- Members `leftVoters` and `rightVoters` cover the two gains.
    ∃ leftVoters rightVoters : Finset ValidatorIndex,
      leftVoters ⊆ members.toList.toFinset ∧ rightVoters ⊆ members.toList.toFinset ∧
      (ForkedBeaconState.mk fork leftEnd).slotPaymentWeight slot -
          (ForkedBeaconState.mk fork common).slotPaymentWeight slot ≤
        stake (fun member => max (effectiveAt ⟨fork, common⟩ member.toNat)
          (effectiveAt ⟨fork, leftEnd⟩ member.toNat)) leftVoters ∧
      (ForkedBeaconState.mk fork rightEnd).slotPaymentWeight slot -
          (ForkedBeaconState.mk fork common).slotPaymentWeight slot ≤
        stake (fun member => max (effectiveAt ⟨fork, common⟩ member.toNat)
          (effectiveAt ⟨fork, rightEnd⟩ member.toNat)) rightVoters ∧
      -- Each member of both cast a slashable pair of votes.
      ∀ member ∈ leftVoters ∩ rightVoters, SlashableIn (left.votes ∪ right.votes) member := by
  obtain ⟨leftRoot, rightRoot, leftRead, rightRead, differ⟩ := conflict
  -- Both runs keep the roots before the common slot, and agree at slot zero.
  have nonzero : slot ≠ 0 := by
    rintro rfl
    apply differ
    by_cases started : 0 < common.slot
    · exact Except.ok.inj ((getBlockRootAtSlot_of_chainSteps left.chainSteps started
        leftRead).symm.trans (getBlockRootAtSlot_of_chainSteps right.chainSteps started rightRead))
    obtain ⟨leftAdvanced, leftFirst, leftZero⟩ :=
      advanceSlotAcross_getBlockRootAtSlot_zero started left.chainSteps leftRead
    obtain ⟨rightAdvanced, rightFirst, rightZero⟩ :=
      advanceSlotAcross_getBlockRootAtSlot_zero started right.chainSteps rightRead
    rw [leftFirst, Except.ok.injEq] at rightFirst
    subst rightAdvanced
    exact Except.ok.inj (leftZero.symm.trans rightZero)
  obtain ⟨leftVoters, leftSub, leftCover, leftVotes⟩ :=
    exists_voters_cover_slotPaymentWeight apart left nonzero epoch lookup leftRead
  obtain ⟨rightVoters, rightSub, rightCover, rightVotes⟩ :=
    exists_voters_cover_slotPaymentWeight apart right nonzero epoch lookup rightRead
  refine ⟨leftVoters, rightVoters, leftSub, rightSub, leftCover, rightCover,
    fun member inBoth => ?_⟩
  obtain ⟨inLeft, inRight⟩ := Finset.mem_inter.mp inBoth
  obtain ⟨leftData, leftVoted, leftEpoch, leftVotedRoot⟩ := leftVotes member inLeft
  obtain ⟨rightData, rightVoted, rightEpoch, rightVotedRoot⟩ := rightVotes member inRight
  -- One target epoch and two roots make a double vote.
  have distinct : leftData ≠ rightData := fun same =>
    differ (leftVotedRoot.symm.trans ((congrArg (·.beaconBlockRoot) same).trans rightVotedRoot))
  exact ⟨leftData, rightData, Set.mem_union_left _ leftVoted, Set.mem_union_right _ rightVoted,
    isSlashableAttestationData_of_double distinct (leftEpoch.trans rightEpoch.symm)⟩

/-- Two payment gains are at most the committee stake at the highest balances, rises and price. -/
theorem paymentWeightGains_le_add_paymentWeightConflictPrice
    {leftEnd rightEnd : BeaconState preset fork}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The left run goes from the common state to `leftEnd`.
    (left : Run config checks ⟨fork, common⟩ ⟨fork, leftEnd⟩)
    -- The right run goes from the common state to `rightEnd`.
    (right : Run config checks ⟨fork, common⟩ ⟨fork, rightEnd⟩)
    -- The slot is not zero, where every vote is same-slot.
    (nonzero : slot ≠ 0)
    -- The slot lies in the current epoch of the common state.
    (epoch : computeEpochAtSlot preset slot = getCurrentEpoch common)
    -- The slot has committee members `members` on the common state.
    {members : Array ValidatorIndex} (lookup : slotCommitteeMembers common slot = .ok members)
    -- The left end records some root `leftRoot` at the slot.
    {leftRoot : Root} (leftRecorded : getBlockRootAtSlot leftEnd slot = .ok leftRoot)
    -- The right end records some root `rightRoot` at the slot.
    {rightRoot : Root} (rightRecorded : getBlockRootAtSlot rightEnd slot = .ok rightRoot) :
    -- The committee of the slot as a set.
    let committee := members.toList.toFinset
    -- Each member's effective balance on the common state.
    let initial := fun member : ValidatorIndex => effectiveAt ⟨fork, common⟩ member.toNat
    -- Each member's largest balance on the common state and at the two ends.
    let highest := fun member : ValidatorIndex => max (initial member)
      (max (effectiveAt ⟨fork, leftEnd⟩ member.toNat) (effectiveAt ⟨fork, rightEnd⟩ member.toNat))
    -- The payment weight of the slot on the common state.
    let before := (ForkedBeaconState.mk fork common).slotPaymentWeight slot
    -- The two gains are at most the stake at the highest balances, the rises and the price.
    (ForkedBeaconState.mk fork leftEnd).slotPaymentWeight slot - before +
        ((ForkedBeaconState.mk fork rightEnd).slotPaymentWeight slot - before) ≤
      stake highest committee + stake (fun member => highest member - initial member) committee +
        paymentWeightConflictPrice common leftEnd rightEnd committee slot := by
  intro committee initial highest before
  obtain ⟨leftWitness, leftWitnessSub, leftWitnessCover, -⟩ :=
    exists_voters_cover_slotPaymentWeight apart left nonzero epoch lookup leftRecorded
  obtain ⟨rightWitness, rightWitnessSub, rightWitnessCover, -⟩ :=
    exists_voters_cover_slotPaymentWeight apart right nonzero epoch lookup rightRecorded
  -- The runs give covering voters, so the least overlap is reached by some pair of voters.
  obtain ⟨leftVoters, rightVoters, leftSub, rightSub, leftCover, rightCover, priceEq⟩ :=
    Nat.sInf_mem (s := {price : Nat | ∃ leftVoters rightVoters : Finset ValidatorIndex,
      leftVoters ⊆ committee ∧ rightVoters ⊆ committee ∧
      _ ≤ stake (fun member => max (initial member) (effectiveAt ⟨fork, leftEnd⟩ member.toNat))
        leftVoters ∧
      _ ≤ stake (fun member => max (initial member) (effectiveAt ⟨fork, rightEnd⟩ member.toNat))
        rightVoters ∧
      price = stake initial (leftVoters ∩ rightVoters)})
      ⟨_, leftWitness, rightWitness, leftWitnessSub, rightWitnessSub, leftWitnessCover,
        rightWitnessCover, rfl⟩
  change paymentWeightConflictPrice common leftEnd rightEnd committee slot = _ at priceEq
  have leftLe : stake (fun member => max (initial member)
      (effectiveAt ⟨fork, leftEnd⟩ member.toNat)) leftVoters ≤ stake highest leftVoters :=
    Finset.sum_le_sum fun _ _ => max_le_max_left _ (le_max_left _ _)
  have rightLe : stake (fun member => max (initial member)
      (effectiveAt ⟨fork, rightEnd⟩ member.toNat)) rightVoters ≤ stake highest rightVoters :=
    Finset.sum_le_sum fun _ _ => max_le_max_left _ (le_max_right _ _)
  -- Counting the union and the overlap counts each side once.
  have split : stake highest (leftVoters ∪ rightVoters) + stake highest (leftVoters ∩ rightVoters) =
      stake highest leftVoters + stake highest rightVoters := Finset.sum_union_inter
  have union : stake highest (leftVoters ∪ rightVoters) ≤ stake highest committee :=
    Finset.sum_le_sum_of_subset (Finset.union_subset leftSub rightSub)
  -- On the overlap, the largest balance is the initial one plus its rise.
  have overlap : stake highest (leftVoters ∩ rightVoters) =
      stake initial (leftVoters ∩ rightVoters) +
        stake (fun member => highest member - initial member) (leftVoters ∩ rightVoters) := by
    rw [stake, stake, stake, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => (Nat.add_sub_cancel' (le_max_left _ _)).symm
  have rises : stake (fun member => highest member - initial member) (leftVoters ∩ rightVoters) ≤
      stake (fun member => highest member - initial member) committee :=
    Finset.sum_le_sum_of_subset (Finset.inter_subset_left.trans leftSub)
  omega

open Classical in
/-- The slashable committee stake on the common state is at least the sum of the slot prices. -/
theorem paymentWeightConflict_slashable_stake {leftEnd rightEnd : BeaconState preset fork}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The left run goes from the common state to `leftEnd`.
    (left : Run config checks ⟨fork, common⟩ ⟨fork, leftEnd⟩)
    -- The right run goes from the common state to `rightEnd`.
    (right : Run config checks ⟨fork, common⟩ ⟨fork, rightEnd⟩)
    -- Slots and their committee members on the common state.
    (slots : Finset Slot) (members : Slot → Array ValidatorIndex)
    -- Each slot lies in the current epoch of the common state.
    (epochs : ∀ slot ∈ slots, computeEpochAtSlot preset slot = getCurrentEpoch common)
    -- Each slot has committee members `members slot` on the common state.
    (lookups : ∀ slot ∈ slots, slotCommitteeMembers common slot = .ok (members slot))
    -- The two ends record different roots at each slot.
    (conflicts : ∀ slot ∈ slots, ∃ leftRoot rightRoot,
      getBlockRootAtSlot leftEnd slot = .ok leftRoot ∧
      getBlockRootAtSlot rightEnd slot = .ok rightRoot ∧ leftRoot ≠ rightRoot) :
    -- The members that cast a slashable pair hold on the common state at least the prices.
    ∑ slot ∈ slots, paymentWeightConflictPrice common leftEnd rightEnd
        (members slot).toList.toFinset slot ≤
      stake (fun member : ValidatorIndex => effectiveAt ⟨fork, common⟩ member.toNat)
        ((slots.biUnion fun slot => (members slot).toList.toFinset).filter
          (SlashableIn (left.votes ∪ right.votes))) := by
  have apartSets := pairwiseDisjoint_slotCommitteeMembers slots members epochs lookups
  have data (slot) (inSlots : slot ∈ slots) :=
    exists_slashable_voters apart left right (epochs slot inSlots) (lookups slot inSlots)
      (conflicts slot inSlots)
  choose! leftVoters rightVoters facts using data
  let overlap := fun slot => leftVoters slot ∩ rightVoters slot
  have sub : ∀ slot ∈ slots, overlap slot ⊆ (members slot).toList.toFinset :=
    fun slot inSlots => Finset.inter_subset_left.trans (facts slot inSlots).1
  -- The overlaps lie in the slashable committee members.
  have within : slots.biUnion overlap ⊆
      (slots.biUnion fun slot => (members slot).toList.toFinset).filter
        (SlashableIn (left.votes ∪ right.votes)) := by
    intro member inUnion
    obtain ⟨slot, inSlots, inOverlap⟩ := Finset.mem_biUnion.mp inUnion
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨slot, inSlots, sub slot inSlots inOverlap⟩,
      (facts slot inSlots).2.2.2.2 member inOverlap⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset within)
  change _ ≤ ∑ member ∈ slots.biUnion overlap, effectiveAt ⟨fork, common⟩ member.toNat
  rw [Finset.sum_biUnion fun s hs t ht ne => (apartSets hs ht ne).mono (sub s hs) (sub t ht)]
  exact Finset.sum_le_sum fun slot inSlots => Nat.sInf_le
    ⟨leftVoters slot, rightVoters slot, (facts slot inSlots).1, (facts slot inSlots).2.1,
      (facts slot inSlots).2.2.1, (facts slot inSlots).2.2.2.1, rfl⟩

end EthLib.Consensus.DirectSafety
