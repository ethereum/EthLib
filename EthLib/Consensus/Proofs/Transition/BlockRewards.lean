module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.SyncAggregate
import EthLib.Consensus.Proofs.Participation

/-!
# Proofs: the rewards paid inside a block

From Altair, a block pays its proposer for slashings, attestations and the sync aggregate.

This module covers the attestations and the sync aggregate.

The rules are these:

- An attestation pays the proposer of the slot one reward.
- That reward sums the weighted base reward of each flag newly set, over the attesters.
- The sum is divided by `(64 - 8) * 64 / 8 = 448`, rounding down.
- Each sync committee member that signed earns the participant reward, and the proposer a share.
- Each member that did not sign pays the participant reward, stopping at zero.
- The participant reward is the total base reward of a slot, weighted and split among the members.
- The proposer share is the participant reward times 8, over 64 - 8 = 56, rounding down.

These rules hold at every fork from Altair.

The Altair beacon chain specification sets 8 and 64, §Constants, Incentivization weights.

From Electra the attesters may come from several committees, as [EIP-7549] specifies.

From Gloas an attestation also weighs a builder payment, as [EIP-7732] specifies.

Neither changes how the rewards are computed.

No EIP specifies the Altair rewards themselves, so this comment states them.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-! ## The sync aggregate -/

/-- The steps of the sync rewards, in committee order, read at one balance. -/
theorem foldlM_applySyncReward_balance {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {chosen : ValidatorIndex}
    -- Any proposer index that the read gives is `chosen`.
    (read : ∀ index, proposer = .ok index → index = chosen) :
    -- The statement holds for each list of members with their bits and each pair of states.
    ∀ {members : List (ValidatorIndex × Bool)} {state after : BeaconState preset fork},
      -- The steps of the members, in order, take `state` to `after`.
      members.foldlM (applySyncReward reward proposerReward proposer) state = .ok after →
      -- The proposer is read only when a member signed, and then the read gives `chosen`.
      ((∃ member ∈ members, member.2 = true) → proposer = .ok chosen) ∧
      -- Each balance at an index `j` of `state` has a balance `final` at `j` after the steps.
      ∀ j balance, state.balances.data[j]? = some balance → ∃ final,
        after.balances.data[j]? = some final ∧
        -- That balance is the fold of the steps over natural numbers, so no addition overflows.
        final.toNat = members.foldl (fun balance member =>
          -- A member that signed adds the reward to its balance.
          if member.2 then balance + (if member.1.toNat = j then reward.toNat else 0) +
            -- The proposer then adds its share to its own balance.
            (if chosen.toNat = j then proposerReward.toNat else 0)
          -- A member that did not sign subtracts the reward from its balance, stopping at zero.
          else if member.1.toNat = j then balance - reward.toNat else balance) balance.toNat
  | [], state, after, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun ⟨_, absent, _⟩ => absurd absent List.not_mem_nil,
      fun _ balance found => ⟨balance, found, rfl⟩⟩
  | member :: members, state, after, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, stepped, folded⟩ := computed
    obtain ⟨later, balances⟩ := foldlM_applySyncReward_balance read folded
    obtain ⟨index, signed⟩ := member
    cases signed with
    | true =>
      obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed rfl stepped
      obtain rfl := read run.proposerIndex run.proposerIndexOk
      refine ⟨fun _ => run.proposerIndexOk, fun j balance found => ?_⟩
      obtain ⟨first, firstFound, firstValue⟩ := balance_increaseBalance run.raisedOk found
      obtain ⟨second, secondFound, secondValue⟩ := balance_increaseBalance run.paidOk firstFound
      obtain ⟨final, finalFound, finalValue⟩ := balances j second secondFound
      refine ⟨final, finalFound, ?_⟩
      rw [finalValue, secondValue, firstValue]
      rfl
    | false =>
      have lowered := (applySyncReward_ok_iff_of_unsigned rfl).mp stepped
      refine ⟨fun ⟨other, member, signer⟩ => ?_, fun j balance found => ?_⟩
      · rcases List.mem_cons.mp member with rfl | member
        · cases signer
        · exact later ⟨other, member, signer⟩
      · obtain ⟨first, firstFound, firstValue⟩ := balance_decreaseBalance lowered found
        obtain ⟨final, finalFound, finalValue⟩ := balances j first firstFound
        refine ⟨final, finalFound, ?_⟩
        rw [finalValue, firstValue]
        rfl

/-- The reward of a sync committee member that signs, for one slot. -/
theorem syncParticipantReward_ok {reward : Gwei}
    -- The reward of a signing member is `reward`.
    (computed : syncParticipantReward state = .ok reward) :
    -- The total active balance is `total`.
    ∃ total perIncrement, getTotalActiveBalance state = .ok total ∧
      -- The base reward per increment is `perIncrement`.
      getBaseRewardPerIncrement preset total = .ok perIncrement ∧
      -- It is the increment times the reward factor, over the root of the total, rounded down.
      perIncrement.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        preset.BASE_REWARD_FACTOR.toNat / total.toNat.sqrt ∧
      -- The reward is that times the active increments, weighted by the sync weight.
      reward.toNat = perIncrement.toNat *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * SYNC_REWARD_WEIGHT.toNat /
          -- Rounding down, it is divided by the weight denominator and the slots of an epoch.
          WEIGHT_DENOMINATOR.toNat / preset.SLOTS_PER_EPOCH.toNat /
            -- Rounding down, it is then divided by the committee size.
            preset.SYNC_COMMITTEE_SIZE.toNat := by
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨total, totalOk, perIncrement, perIncrementOk, computed⟩ := computed
  obtain ⟨increments, incrementsOk, base, baseOk, weighted, weightedOk, perEpoch, perEpochOk,
    perSlot, perSlotOk, rewardOk⟩ := computed
  have perIncrementValue := perIncrementOk
  simp only [getBaseRewardPerIncrement, liftArith, mapError_ok_iff,
    bind_ok_iff] at perIncrementValue
  obtain ⟨scaled, scaledOk, rootOk⟩ := perIncrementValue
  rw [mulChecked_ok_iff] at scaledOk baseOk weightedOk
  rw [divChecked_ok_iff] at incrementsOk perEpochOk perSlotOk rewardOk rootOk
  refine ⟨total, perIncrement, totalOk, perIncrementOk, ?_, ?_⟩
  · rw [rootOk.2, scaledOk.2, toNat_integerSquareroot]
  · rw [rewardOk.2, perSlotOk.2, perEpochOk.2, weightedOk.2, baseOk.2, incrementsOk.2]

/-- The reward of a sync committee member that signs, times the committee size, is below `2^58`. -/
theorem syncParticipantReward_mul_lt {reward : Gwei}
    (computed : syncParticipantReward state = .ok reward) :
    preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat < 2 ^ 58 := by
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨total, -, perIncrement, -, computed⟩ := computed
  obtain ⟨increments, -, base, -, weighted, -, perEpoch, perEpochOk, perSlot, perSlotOk,
    rewardOk⟩ := computed
  rw [divChecked_ok_iff] at perEpochOk perSlotOk rewardOk
  -- The reward of each seat splits the reward of a slot, which is at most that of an epoch.
  have share : preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat ≤ perSlot.toNat := by
    rw [rewardOk.2, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have slot : perSlot.toNat ≤ perEpoch.toNat := by
    rw [perSlotOk.2]
    exact Nat.div_le_self _ _
  -- The reward of an epoch is a 64-bit product divided by the weight denominator, 64.
  --
  -- The denominator: Altair beacon chain specification, §Constants, Incentivization weights.
  have epoch : perEpoch.toNat = weighted.toNat / 64 := perEpochOk.2
  have wide := weighted.toNat_lt_size
  simp only [UInt64.size] at wide
  omega

/-- The sync aggregate step, from Altair, at each balance. -/
theorem processSyncAggregate_balance {config : Config} {checks : SignatureChecks}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {aggregate : SyncAggregate preset}
    -- The sync aggregate step takes `state` to `after`.
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    -- Some rewards, list of members and proposer index describe the step.
    ∃ (reward proposerReward : Gwei) (members : Array ValidatorIndex) (chosen : ValidatorIndex),
      -- The participant reward is the weighted total base reward of a slot, split among members.
      syncParticipantReward state = .ok reward ∧
      -- The proposer share is the reward times its weight, over the denominator less that weight.
      proposerReward.toNat =
        -- It rounds down, and it is the reward times 8, over 64 - 8 = 56.
        --
        -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
        reward.toNat * PROPOSER_WEIGHT.toNat / (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) ∧
      -- The members are the first validators that hold the keys of the committee, in its order.
      (state.currentSyncCommittee altair).value.pubkeys.toArray.mapM
        (validatorIndexOfPubkey state) = .ok members ∧
      -- The proposer is the one of the state before the step, read only when a member signed.
      ((∃ member ∈ (members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
        member.2 = true) → getBeaconProposerIndex state = .ok chosen) ∧
      -- Each balance at an index `j` of `state` has a balance `final` at `j` after the step.
      ∀ j balance, state.balances.data[j]? = some balance → ∃ final,
        after.balances.data[j]? = some final ∧
        -- That balance is a fold over natural numbers, so no addition overflows.
        final.toNat = (members.zip aggregate.syncCommitteeBits.bits.toArray).toList.foldl
          -- The steps run in committee order, so a member listed twice is paid twice.
          (fun balance member =>
            -- Each member that signed earns the participant reward.
            if member.2 then balance + (if member.1.toNat = j then reward.toNat else 0) +
              -- The proposer then earns its share.
              (if chosen.toNat = j then proposerReward.toNat else 0)
            -- Each member that did not sign pays the participant reward, stopping at zero.
            else if member.1.toNat = j then balance - reward.toNat else balance) balance.toNat := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have shareOk := run.proposerRewardOk
  simp only [syncProposerReward, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at shareOk
  obtain ⟨scaled, scaledOk, proposerRewardOk⟩ := shareOk
  rw [mulChecked_ok_iff] at scaledOk
  rw [divChecked_ok_iff] at proposerRewardOk
  -- The proposer is fixed when the state has one, and otherwise no member signed.
  let chosen : ValidatorIndex := match getBeaconProposerIndex state with
    | .ok index => index
    | .error _ => 0
  have read : ∀ index, getBeaconProposerIndex state = .ok index → index = chosen := by
    intro index found
    simp [chosen, found]
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  obtain ⟨signed, balances⟩ := foldlM_applySyncReward_balance read folded
  refine ⟨run.reward, run.proposerReward, run.members, chosen, run.rewardOk, ?_, run.membersOk,
    signed, balances⟩
  rw [proposerRewardOk.2, scaledOk.2]
  rfl

/-- When every member signed, the closed form of the sync rewards keeps or raises a balance. -/
private theorem le_foldl_syncReward_of_signed (reward proposerReward : Gwei)
    (chosen : ValidatorIndex) (j : Nat) :
    -- Every member signed.
    ∀ {members : List (ValidatorIndex × Bool)} (start : Nat), (∀ m ∈ members, m.2 = true) →
      -- The balance at position `j` after the rewards of the members, from `start`.
      let final := members.foldl (fun balance member =>
        if member.2 then balance + (if member.1.toNat = j then reward.toNat else 0) +
          (if chosen.toNat = j then proposerReward.toNat else 0)
        else if member.1.toNat = j then balance - reward.toNat else balance) start
      -- The balance does not fall.
      start ≤ final ∧
        -- It gains at least the reward when a member is at `j`.
        ((∃ m ∈ members, m.1.toNat = j) → start + reward.toNat ≤ final)
  | [], start, _ => ⟨Nat.le_refl start, fun ⟨_, absent, _⟩ => absurd absent List.not_mem_nil⟩
  | member :: members, start, signed => by
    obtain ⟨index, bit⟩ := member
    obtain rfl : bit = true := signed _ List.mem_cons_self
    obtain ⟨kept, raised⟩ := le_foldl_syncReward_of_signed reward proposerReward chosen j
      (start + (if index.toNat = j then reward.toNat else 0) +
        (if chosen.toNat = j then proposerReward.toNat else 0))
      fun m member => signed m (List.mem_cons_of_mem _ member)
    simp only [List.foldl_cons, ↓reduceIte]
    refine ⟨by omega, fun ⟨m, member, same⟩ => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    · have same : index.toNat = j := same
      simp only [same, ↓reduceIte] at kept ⊢
      omega
    · have := raised ⟨m, member, same⟩
      omega

/-- From Altair, running the sync aggregate step again changes its result or fails.

It needs a positive reward, and every member of the committee to have signed. -/
theorem processSyncAggregate_replay_ne {checks : SignatureChecks}
    {altair : .altair ≤ fork} {aggregate : SyncAggregate preset}
    (run : SyncAggregateRun config checks state altair aggregate) (positive : 0 < run.reward)
    (signed : ∀ m ∈ (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      m.2 = true) :
    processSyncAggregate config checks run.result altair aggregate ≠ .ok run.result := by
  intro same
  rw [processSyncAggregate_replay, ← Array.foldlM_toList] at same
  obtain ⟨first, rest, split⟩ := List.exists_cons_of_ne_nil run.members_ne_nil
  -- The first member signed, so the balance at its index exists in the result.
  have inside : first.1.toNat < run.result.balances.data.size := by
    have stepped := same
    rw [split, List.foldlM_cons, bind_ok_iff] at stepped
    obtain ⟨_, step, -⟩ := stepped
    have member : first ∈ (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList :=
      split ▸ List.mem_cons_self
    obtain ⟨paid, -⟩ := applySyncReward_ok_of_signed (signed first member) step
    exact (increaseBalance_eq_ok_iff.mp paid.raisedOk).1
  -- The proposer is fixed when the state has one, and otherwise no member signed.
  let chosen : ValidatorIndex := match getBeaconProposerIndex state with
    | .ok index => index
    | .error _ => 0
  have read : ∀ index, getBeaconProposerIndex state = .ok index → index = chosen := by
    intro index found
    simp [chosen, found]
  -- The fold returns the result unchanged, yet it adds the reward at the first member.
  obtain ⟨-, balances⟩ := foldlM_applySyncReward_balance read same
  obtain ⟨final, found, value⟩ := balances first.1.toNat _ (Array.getElem?_eq_getElem inside)
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  subst found
  obtain ⟨-, raised⟩ := le_foldl_syncReward_of_signed run.reward run.proposerReward chosen
    first.1.toNat (run.result.balances.data[first.1.toNat]).toNat signed
  have := raised ⟨first, split ▸ List.mem_cons_self, rfl⟩
  have : 0 < run.reward.toNat := positive
  omega


/-- Credits paid to validator `j` by one sync committee seat entry. -/
private def syncSeatGain (reward proposerReward : Gwei) (proposer : ValidatorIndex)
    (j : Nat) (seat : ValidatorIndex × Bool) : Nat :=
  if seat.2 then
    (if seat.1.toNat = j then reward.toNat else 0) +
      (if proposer.toNat = j then proposerReward.toNat else 0)
  else 0

/-- Penalty debited from validator `j` by one sync committee seat entry. -/
private def syncSeatLoss (reward : Gwei) (j : Nat) (seat : ValidatorIndex × Bool) : Nat :=
  if seat.2 then 0 else if seat.1.toNat = j then reward.toNat else 0

/-- Every initial balance has room for all credits and covers all debits whenever credited. -/
private def syncSettlementSafe {preset : Preset} {fork : Fork}
    (reward proposerReward : Gwei) (proposer : ValidatorIndex)
    (seats : List (ValidatorIndex × Bool)) (before : BeaconState preset fork) : Prop :=
  ∀ j b, before.balances.data[j]? = some b →
    let gain := (seats.map (syncSeatGain reward proposerReward proposer j)).sum
    let loss := (seats.map (syncSeatLoss reward j)).sum
    b.toNat + gain < 2 ^ 64 ∧ (gain = 0 ∨ loss ≤ b.toNat)

/-- Each validator ends at its initial balance minus all debits, then plus all credits. -/
private def syncSettlementResult {preset : Preset} {fork : Fork}
    (reward proposerReward : Gwei) (proposer : ValidatorIndex)
    (seats : List (ValidatorIndex × Bool)) (before after : BeaconState preset fork) : Prop :=
  ∀ j b, before.balances.data[j]? = some b →
    ∃ z, after.balances.data[j]? = some z ∧
      z.toNat =
        b.toNat - (seats.map (syncSeatLoss reward j)).sum +
          (seats.map (syncSeatGain reward proposerReward proposer j)).sum

/-- Increasing a balance succeeds when the index is in range and the sum fits in 64 bits. -/
private theorem increaseBalance_ok_of_headroom {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork} (index : ValidatorIndex) (amount : Gwei)
    (inRange : index.toNat < state.balances.data.size)
    (fits : ∀ b, state.balances.data[index.toNat]? = some b → b.toNat + amount.toNat < 2 ^ 64) :
    ∃ next, increaseBalance state index amount = .ok next :=
  ⟨_, increaseBalance_eq_ok_iff.mpr ⟨inRange, fits _ (Array.getElem?_eq_getElem inRange), rfl⟩⟩

/-- One sync reward step succeeds when indices are in range and every balance has room. -/
private theorem applySyncReward_ok_of_headroom {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork} (reward proposerReward : Gwei) (proposer : ValidatorIndex)
    {seat : ValidatorIndex × Bool}
    -- The proposer index is within the balance table.
    (proposerInRange : proposer.toNat < state.balances.data.size)
    -- The seat index is within the balance table.
    (seatInRange : seat.1.toNat < state.balances.data.size)
    -- Every balance fits the credit added by this seat.
    (fits : ∀ j b, state.balances.data[j]? = some b →
      b.toNat + syncSeatGain reward proposerReward proposer j seat < 2 ^ 64) :
    -- The single reward step succeeds.
    ∃ next, applySyncReward reward proposerReward (.ok proposer) state seat = .ok next := by
  cases sign : seat.2 with
  | false =>
    exact ⟨_, (applySyncReward_ok_iff_of_unsigned sign).mpr
      (decreaseBalance_eq_ok_iff.mpr ⟨seatInRange, rfl⟩)⟩
  | true =>
    have head := fits seat.1.toNat
    simp only [syncSeatGain, sign, ↓reduceIte] at head
    obtain ⟨mid, raised⟩ :=
      increaseBalance_ok_of_headroom seat.1 reward seatInRange (fun b read => by
        have := head b read; omega)
    have sameSize := (sameSizes_increaseBalance raised).2
    have idx : proposer.toNat < mid.balances.data.size := by omega
    obtain ⟨after, paid⟩ := increaseBalance_ok_of_headroom proposer proposerReward idx (by
      intro b found
      obtain ⟨val, seen, amount⟩ := balance_increaseBalance raised
        (Array.getElem?_eq_getElem proposerInRange)
      rw [found] at seen
      cases seen
      have room := fits proposer.toNat _ (Array.getElem?_eq_getElem proposerInRange)
      simp only [syncSeatGain, sign, ↓reduceIte] at room
      omega)
    exact ⟨after,
      applySyncReward_eq_result_of_signed sign ⟨mid, proposer, after, raised, rfl, paid⟩⟩

/-- One successful sync reward step changes each balance by its seat gain minus its seat loss. -/
private theorem applySyncReward_balance_step {preset : Preset} {fork : Fork}
    {before after : BeaconState preset fork}
    (reward proposerReward : Gwei) (proposer : ValidatorIndex) {seat : ValidatorIndex × Bool}
    -- The single sync reward step succeeds.
    (step : applySyncReward reward proposerReward (.ok proposer) before seat = .ok after)
    -- Validator `j` has initial balance `b`.
    {j : Nat} {b : Gwei} (found : before.balances.data[j]? = some b) :
    -- Its post-step balance adds the seat gain and subtracts the seat loss.
    ∃ z, after.balances.data[j]? = some z ∧
      z.toNat =
        b.toNat + syncSeatGain reward proposerReward proposer j seat -
          syncSeatLoss reward j seat := by
  have single : [seat].foldlM (applySyncReward reward proposerReward (.ok proposer)) before =
      .ok after := by
    rw [List.foldlM_cons, step, ok_bind]
    rfl
  obtain ⟨z, seen, eq⟩ := (foldlM_applySyncReward_balance (chosen := proposer)
    (fun _ h => (Except.ok.inj h).symm) single).2 j b found
  refine ⟨z, seen, ?_⟩
  by_cases own : seat.1.toNat = j <;> cases sign : seat.2 <;>
    simp [sign, syncSeatGain, syncSeatLoss, own, Nat.add_assoc] at eq ⊢ <;> exact eq

/-- Under headroom and debit-coverage, folding succeeds with the debit-first balance table. -/
private theorem foldlM_applySyncReward_of_safe {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork} (reward proposerReward : Gwei) (proposer : ValidatorIndex)
    (seats : List (ValidatorIndex × Bool))
    -- The proposer index is within the balance table.
    (proposerInRange : proposer.toNat < state.balances.data.size)
    -- Every seat index is within the balance table.
    (seatsInRange : ∀ m ∈ seats, m.1.toNat < state.balances.data.size)
    -- Every initial balance satisfies the headroom and debit-coverage condition.
    (safe : syncSettlementSafe reward proposerReward proposer seats state) :
    -- Folding all seats succeeds and produces the debit-first balance table.
    ∃ after, seats.foldlM (applySyncReward reward proposerReward (.ok proposer)) state = .ok after ∧
      syncSettlementResult reward proposerReward proposer seats state after := by
  induction seats generalizing state with
  | nil => exact ⟨state, rfl, fun _ b h => ⟨b, h, by simp⟩⟩
  | cons seat rest ih =>
    obtain ⟨mid, step⟩ := applySyncReward_ok_of_headroom reward proposerReward proposer
      proposerInRange (seatsInRange seat (by simp)) (by
        intro j b found
        have room := (safe j b found).1
        simp only [List.map_cons, List.sum_cons] at room
        omega)
    have size := (sameSizes_applySyncReward step).2
    have tailSafe : syncSettlementSafe reward proposerReward proposer rest mid := by
      intro j z seen
      have bound := (Array.getElem?_eq_some_iff.mp seen).1
      rw [size] at bound
      have found := Array.getElem?_eq_getElem bound
      obtain ⟨v, hv, amount⟩ :=
        applySyncReward_balance_step reward proposerReward proposer step found
      rw [seen] at hv
      cases hv
      have room := safe j _ found
      simp only [List.map_cons, List.sum_cons] at room
      dsimp only
      omega
    obtain ⟨after, tailRun, rows⟩ := ih (by omega) (fun i hi => by
      rw [size]
      exact seatsInRange i (List.mem_cons_of_mem _ hi)) tailSafe
    refine ⟨after, by rw [List.foldlM_cons, step, ok_bind]; exact tailRun, ?_⟩
    intro j b found
    obtain ⟨z, seen, n⟩ := applySyncReward_balance_step reward proposerReward proposer step found
    obtain ⟨v, hv, amount⟩ := rows j _ seen
    have room := safe j b found
    refine ⟨v, hv, ?_⟩
    simp only [List.map_cons, List.sum_cons] at room ⊢
    omega

/-- Folding only the signed seats adds the total seat gain to each balance. -/
private theorem foldlM_applySyncReward_signed {preset : Preset} {fork : Fork}
    {before after : BeaconState preset fork} (reward proposerReward : Gwei)
    (proposer : ValidatorIndex) (seats : List (ValidatorIndex × Bool))
    -- Folding all signed seats succeeds.
    (ok : (seats.filter Prod.snd).foldlM
      (applySyncReward reward proposerReward (.ok proposer)) before = .ok after)
    -- Validator `j` has initial balance `b`.
    {j : Nat} {b : Gwei} (seen : before.balances.data[j]? = some b) :
    -- Its resulting balance equals `b` plus all credits from signed seats.
    ∃ z, after.balances.data[j]? = some z ∧
      z.toNat = b.toNat + (seats.map (syncSeatGain reward proposerReward proposer j)).sum := by
  induction seats generalizing before b with
  | nil =>
    cases ok
    exact ⟨b, seen, by simp⟩
  | cons seat rest ih =>
    cases h : seat.2 with
    | false =>
      simp [h] at ok
      simpa [syncSeatGain, h] using ih ok seen
    | true =>
      simp only [List.filter_cons, h, ↓reduceIte, List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨mid, step, later⟩ := ok
      obtain ⟨v, found, amount⟩ := applySyncReward_balance_step reward proposerReward proposer
        step seen
      obtain ⟨z, hz, eq⟩ := ih later found
      refine ⟨z, hz, ?_⟩
      simp only [syncSeatLoss, h, ↓reduceIte, List.map_cons, List.sum_cons] at amount ⊢
      omega

/-- Folding only the unsigned seats subtracts the total seat loss from each balance. -/
private theorem foldlM_applySyncReward_missed {preset : Preset} {fork : Fork}
    {before after : BeaconState preset fork} (reward proposerReward : Gwei)
    (proposer : ValidatorIndex) (seats : List (ValidatorIndex × Bool))
    -- Folding all unsigned seats succeeds.
    (ok : (seats.filter (fun m => !m.2)).foldlM
      (applySyncReward reward proposerReward (.ok proposer)) before = .ok after)
    -- Validator `j` has initial balance `b`.
    {j : Nat} {b : Gwei} (seen : before.balances.data[j]? = some b) :
    -- Its resulting balance equals `b` minus all penalties from unsigned seats.
    ∃ z, after.balances.data[j]? = some z ∧
      z.toNat = b.toNat - (seats.map (syncSeatLoss reward j)).sum := by
  induction seats generalizing before b with
  | nil =>
    cases ok
    exact ⟨b, seen, by simp⟩
  | cons seat rest ih =>
    cases h : seat.2 with
    | true =>
      simp [h] at ok
      simpa [syncSeatLoss, h] using ih ok seen
    | false =>
      simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, List.foldlM_cons,
        bind_ok_iff] at ok
      obtain ⟨mid, step, later⟩ := ok
      obtain ⟨v, found, amount⟩ := applySyncReward_balance_step reward proposerReward proposer
        step seen
      obtain ⟨z, hz, eq⟩ := ih later found
      refine ⟨z, hz, ?_⟩
      simp only [syncSeatGain, h, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons] at amount ⊢
      omega

/-- Mapping and summing natural numbers over a list is invariant under permutation. -/
private theorem sum_map_of_perm {α : Type} {xs ys : List α} (perm : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

/-- Every permutation of sync reward writes settles to the same debit-first balance table.

This holds exactly when each balance fits all credits and each credited balance covers its debits.
-/
theorem foldlM_applySyncReward_perm_iff {preset : Preset} {fork : Fork}
    (reward proposerReward : Gwei) (proposer : ValidatorIndex)
    (state : BeaconState preset fork) (seats : List (ValidatorIndex × Bool))
    -- The proposer index is in range of the balance table.
    (proposerInRange : proposer.toNat < state.balances.data.size)
    -- Every committee seat index is in range of the balance table.
    (seatsInRange : ∀ m ∈ seats, m.1.toNat < state.balances.data.size) :
    -- Total credits paid to validator `j` across all signed seats.
    let gain := fun j => (seats.map fun m =>
      if m.2 then (if m.1.toNat = j then reward.toNat else 0) +
        (if proposer.toNat = j then proposerReward.toNat else 0) else 0).sum
    -- Total penalties debited from validator `j` across all unsigned seats.
    let loss := fun j => (seats.map fun m =>
      if m.2 then 0 else if m.1.toNat = j then reward.toNat else 0).sum
    -- Every permutation succeeds and reaches the debit-first balance table.
    (∀ permSeats : List (ValidatorIndex × Bool), permSeats.Perm seats →
      ∃ after, permSeats.foldlM (applySyncReward reward proposerReward (.ok proposer)) state =
        .ok after ∧
        ∀ j b, state.balances.data[j]? = some b →
          ∃ z, after.balances.data[j]? = some z ∧ z.toNat = b.toNat - loss j + gain j) ↔
    -- Each initial balance fits all its credits and covers all its debits whenever credited.
    ∀ j b, state.balances.data[j]? = some b →
      b.toNat + gain j < 2 ^ 64 ∧ (gain j = 0 ∨ loss j ≤ b.toNat) := by
  change (∀ permSeats : List (ValidatorIndex × Bool), permSeats.Perm seats →
    ∃ after, permSeats.foldlM (applySyncReward reward proposerReward (.ok proposer)) state =
      .ok after ∧
      syncSettlementResult reward proposerReward proposer seats state after) ↔
    syncSettlementSafe reward proposerReward proposer seats state
  constructor
  · intro all j b found
    -- Run all signed seats before all unsigned seats to test peak balance and non-saturation.
    obtain ⟨after, ok, rows⟩ := all _ (List.filter_append_perm Prod.snd seats)
    rw [List.foldlM_append, bind_ok_iff] at ok
    obtain ⟨mid, first, second⟩ := ok
    obtain ⟨z, hz, gained⟩ := foldlM_applySyncReward_signed reward proposerReward proposer seats
      first found
    obtain ⟨v, hv, lost⟩ := foldlM_applySyncReward_missed reward proposerReward proposer seats
      second hz
    obtain ⟨w, hw, settled⟩ := rows j b found
    rw [hv] at hw
    cases hw
    have bound := z.toNat_lt
    dsimp only
    omega
  · intro safe permSeats perm
    have same : syncSettlementSafe reward proposerReward proposer permSeats state := by
      intro j b found
      dsimp only
      rw [sum_map_of_perm perm (syncSeatGain reward proposerReward proposer j),
        sum_map_of_perm perm (syncSeatLoss reward j)]
      exact safe j b found
    obtain ⟨after, ok, rows⟩ := foldlM_applySyncReward_of_safe reward proposerReward proposer
      permSeats proposerInRange (fun m h => seatsInRange m (perm.mem_iff.mp h)) same
    refine ⟨after, ok, fun j b found => ?_⟩
    rw [← sum_map_of_perm perm (syncSeatLoss reward j),
      ← sum_map_of_perm perm (syncSeatGain reward proposerReward proposer j)]
    exact rows j b found

/-! ## The proposer reward of an attestation -/

/-- Adding one participation flag keeps whether another flag is set. -/
theorem hasFlag_addFlag_of_ne (flags : ParticipationFlags)
    {added other : Fin PARTICIPATION_FLAG_WEIGHTS.length} (different : other ≠ added) :
    hasFlag (addFlag flags added.val.toUInt64) other.val.toUInt64 =
      hasFlag flags other.val.toUInt64 := by
  -- The bits of two different flags do not overlap.
  have apart : ∀ added other : Fin PARTICIPATION_FLAG_WEIGHTS.length, other ≠ added →
      flagBit added.val.toUInt64 &&& flagBit other.val.toUInt64 = 0 := by decide
  have disjoint := congrArg UInt8.toBitVec (apart added other different)
  simp only [hasFlag, addFlag]
  congr 1
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or]
  ext k
  have bit := congrArg (·[k]) disjoint
  simp only [UInt8.toBitVec_and, BitVec.getElem_and, UInt8.toBitVec_zero,
    BitVec.getElem_zero] at bit
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases h₁ : (flags.toBitVec)[k] <;> cases h₂ : (flagBit added.val.toUInt64).toBitVec[k] <;>
    cases h₃ : (flagBit other.val.toUInt64).toBitVec[k] <;> simp_all

/-- The proposer numerator of one attester: its weighted base reward for each flag newly set.

A flag is newly set when the attestation earns it and the attester's flags did not have it. -/
def newFlagsNumerator (earned : List UInt64) (flags : ParticipationFlags) (base : Gwei) : Nat :=
  ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
    if flag.val.toUInt64 ∈ earned ∧ hasFlag flags flag.val.toUInt64 = false then
      base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat else 0).sum

/-- Setting the flags of one attester in turn, with no flag twice in the list. -/
private theorem foldlM_addFlagReward {total : Gwei} {earned : List UInt64}
    {index : ValidatorIndex} :
    -- The statement holds for each list of flags, and the flags and numerators before and after.
    ∀ {flagList : List (Fin PARTICIPATION_FLAG_WEIGHTS.length)} {flags flags' : ParticipationFlags}
      -- No flag is twice in the list.
      {numerator numerator' : Gwei}, flagList.Nodup →
      -- Setting the flags of the list in turn takes the flags and the numerator to new ones.
      flagList.foldlM (addFlagReward state total earned index) (flags, numerator) =
        .ok (flags', numerator') →
      -- A flag is set after when it was set before, or when it is in the list and earned.
      (∀ flag, hasFlag flags' flag.val.toUInt64 = (hasFlag flags flag.val.toUInt64 ||
        decide (flag ∈ flagList ∧ flag.val.toUInt64 ∈ earned))) ∧
      -- The base reward `base` is read whenever some flag of the list is newly set.
      ∃ base, (∀ flag ∈ flagList, flag.val.toUInt64 ∈ earned →
          hasFlag flags flag.val.toUInt64 = false → getBaseReward state total index = .ok base) ∧
        -- The numerator gains `base` times the weight of each flag newly set, without overflow.
        numerator'.toNat = numerator.toNat + (flagList.map fun flag =>
          -- A flag is newly set when it is earned and was not set before the first step.
          if flag.val.toUInt64 ∈ earned ∧ hasFlag flags flag.val.toUInt64 = false then
            base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat else 0).sum
  | [], flags, flags', numerator, numerator', _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨fun _ => by simp, 0, fun _ absent => absurd absent List.not_mem_nil, by simp⟩
  | flag :: flagList, flags, flags', numerator, numerator', distinct, computed => by
    rw [List.nodup_cons] at distinct
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middleFlags, middle⟩, stepped, folded⟩ := computed
    obtain ⟨kept, base, based, sum⟩ := foldlM_addFlagReward distinct.2 folded
    -- The step sets at most its own flag, and only when the attestation earns it.
    have step : ∀ other, hasFlag middleFlags other.val.toUInt64 =
        (hasFlag flags other.val.toUInt64 ||
          decide (other = flag ∧ flag.val.toUInt64 ∈ earned)) := by
      intro other
      simp only [addFlagReward] at stepped
      split at stepped
      · rename_i newly
        simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at stepped
        obtain ⟨_, _, _, _, _, _, rfl, _⟩ := stepped
        by_cases equal : other = flag
        · subst equal
          simp [hasFlag_addFlag, newly.1]
        · rw [hasFlag_addFlag_of_ne flags equal]
          simp [equal]
      · rename_i old
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
        obtain ⟨rfl, _⟩ := stepped
        by_cases equal : other = flag
        · subst equal
          by_cases earnedFlag : other.val.toUInt64 ∈ earned
          · -- An earned flag that the step did not set was set already.
            cases set : hasFlag flags other.val.toUInt64
            · exact absurd ⟨earnedFlag, set⟩ old
            · simp
          · simp [earnedFlag]
        · simp [equal]
    -- So the later flags read as before it.
    have same : ∀ other ∈ flagList,
        hasFlag middleFlags other.val.toUInt64 = hasFlag flags other.val.toUInt64 := by
      intro other member
      have different : other ≠ flag := fun equal => distinct.1 (equal ▸ member)
      rw [step other]
      simp [different]
    have rest : (flagList.map fun other =>
        if other.val.toUInt64 ∈ earned ∧ hasFlag middleFlags other.val.toUInt64 = false then
          base.toNat * PARTICIPATION_FLAG_WEIGHTS[other].toNat else 0) =
        flagList.map fun other =>
          if other.val.toUInt64 ∈ earned ∧ hasFlag flags other.val.toUInt64 = false then
            base.toNat * PARTICIPATION_FLAG_WEIGHTS[other].toNat else 0 :=
      List.map_congr_left fun other member => by rw [same other member]
    have full : ∀ other, hasFlag flags' other.val.toUInt64 =
        (hasFlag flags other.val.toUInt64 ||
          decide (other ∈ flag :: flagList ∧ other.val.toUInt64 ∈ earned)) := by
      intro other
      rw [kept other, step other]
      by_cases equal : other = flag
      · subst equal
        cases hasFlag flags other.val.toUInt64 <;> simp
      · simp [equal]
    simp only [addFlagReward] at stepped
    split at stepped
    · rename_i newly
      simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨reward, rewardOk, weighted, weightedOk, added, addedOk, _, rfl⟩ := stepped
      rw [mulChecked_ok_iff] at weightedOk
      rw [addChecked_ok_iff] at addedOk
      -- The base reward is read once, so every newly set flag reads the same one.
      have agree : ∀ other ∈ flagList, other.val.toUInt64 ∈ earned →
          hasFlag flags other.val.toUInt64 = false → base = reward := by
        intro other member earnedOther unset
        have := based other member earnedOther (by rw [same other member]; exact unset)
        rw [rewardOk] at this
        exact (Except.ok.inj this).symm
      refine ⟨full, reward, fun other member earnedOther unset => ?_, ?_⟩
      · rcases List.mem_cons.mp member with rfl | member
        · exact rewardOk
        · rw [← agree other member earnedOther unset]
          exact based other member earnedOther (by rw [same other member]; exact unset)
      · rw [sum, rest, addedOk.2, weightedOk.2, List.map_cons, List.sum_cons]
        simp only [newly, and_self, ↓reduceIte]
        have congr : (flagList.map fun other =>
            if other.val.toUInt64 ∈ earned ∧ hasFlag flags other.val.toUInt64 = false then
              base.toNat * PARTICIPATION_FLAG_WEIGHTS[other].toNat else 0) =
            flagList.map fun other =>
              if other.val.toUInt64 ∈ earned ∧ hasFlag flags other.val.toUInt64 = false then
                reward.toNat * PARTICIPATION_FLAG_WEIGHTS[other].toNat else 0 :=
          List.map_congr_left fun other member => by
            split
            · rename_i both
              rw [agree other member both.1 both.2]
            · rfl
        rw [congr]
        omega
    · rename_i old
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      refine ⟨full, base, fun other member earnedOther unset => ?_, ?_⟩
      · rcases List.mem_cons.mp member with rfl | member
        · exact absurd ⟨earnedOther, unset⟩ old
        · exact based other member earnedOther (by rw [same other member]; exact unset)
      · rw [sum, rest, List.map_cons, List.sum_cons]
        simp only [old, ↓reduceIte]
        omega

/-- The flags of some attesters, each named once, set in turn. -/
private theorem foldlM_addAttesterFlags_full {total : Gwei} {earned : List UInt64} :
    -- The statement holds for each list of attesters, participation, numerator and result.
    ∀ {attesters : List ValidatorIndex} {participation : EpochParticipation preset fork}
      {numerator : Gwei} {result : EpochParticipation preset fork × Gwei},
      -- Each attester is named once.
      (attesters.map UInt64.toNat).Nodup →
      -- Setting the flags of the attesters in turn gives `result`.
      attesters.foldlM (addAttesterFlags state total earned) (participation, numerator) =
        .ok result →
      -- The flags of the other validators stay.
      (∀ i, (∀ attester ∈ attesters, attester.toNat ≠ i) →
        result.1.data[i]? = participation.data[i]?) ∧
      -- Each attester has a share: its flags before the attestation and a base reward.
      ∃ shares : List (ValidatorIndex × ParticipationFlags × Gwei),
        -- The shares name the attesters, in order.
        shares.map (·.1) = attesters ∧
        -- The flags of each share are those of its attester before the attestation.
        (∀ share ∈ shares, participation.data[share.1.toNat]? = some share.2.1 ∧
          -- If the attester earns a flag it lacks, its base reward is the one of the share.
          ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, flag.val.toUInt64 ∈ earned →
            hasFlag share.2.1 flag.val.toUInt64 = false →
              getBaseReward state total share.1 = .ok share.2.2) ∧
        -- Each attester then holds its flags before the attestation, and every earned flag.
        (∀ share ∈ shares, ∃ flags', result.1.data[share.1.toNat]? = some flags' ∧
          ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, hasFlag flags' flag.val.toUInt64 =
            (hasFlag share.2.1 flag.val.toUInt64 || decide (flag.val.toUInt64 ∈ earned))) ∧
        -- The numerator gains, for each share, the weighted base reward of each new flag.
        result.2.toNat = numerator.toNat +
          -- A flag is new when it is earned and the share's flags before the attestation lack it.
          (shares.map fun share => newFlagsNumerator earned share.2.1 share.2.2).sum
  | [], participation, numerator, result, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun _ _ => rfl, [], rfl, fun _ absent => absurd absent List.not_mem_nil,
      fun _ absent => absurd absent List.not_mem_nil, by simp⟩
  | attester :: attesters, participation, numerator, result, distinct, computed => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middle, middleNumerator⟩, stepped, folded⟩ := computed
    obtain ⟨kept, shares, named, facts, written', sum⟩ :=
      foldlM_addAttesterFlags_full distinct.2 folded
    unfold addAttesterFlags at stepped
    dsimp only at stepped
    split at stepped
    · rename_i inside
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨⟨flags, raised⟩, loop, written, rfl⟩ := stepped
      obtain ⟨set, base, based, raisedValue⟩ := foldlM_addFlagReward (List.nodup_finRange _) loop
      -- The step writes only the attester's own flags.
      have other : ∀ i, attester.toNat ≠ i → middle.data[i]? = participation.data[i]? := by
        intro i different
        rw [← written]
        simp [different]
      refine ⟨fun i absent => ?_, (attester, participation.data[attester.toNat], base) :: shares,
        by simp [named], fun share member => ?_, fun share member => ?_, ?_⟩
      · rw [kept i fun later member => absent later (List.mem_cons_of_mem _ member)]
        exact other i (absent attester List.mem_cons_self)
      · rcases List.mem_cons.mp member with rfl | member
        · exact ⟨Array.getElem?_eq_getElem inside, fun flag earnedFlag unset =>
            based flag (List.mem_finRange _) earnedFlag unset⟩
        · obtain ⟨found, reads⟩ := facts share member
          refine ⟨?_, reads⟩
          rw [← other share.1.toNat fun same => distinct.1 ?_]
          · exact found
          · rw [same, ← named]
            exact List.mem_map_of_mem (List.mem_map_of_mem member)
      · rcases List.mem_cons.mp member with rfl | member
        · -- The later steps keep the attester's flags, which this step wrote.
          refine ⟨flags, ?_, fun flag => by simp [set flag, List.mem_finRange]⟩
          rw [kept _ fun later member same => distinct.1 (by
              rw [← same]
              exact List.mem_map_of_mem member), ← written]
          simp
        · exact written' share member
      · rw [sum, raisedValue, List.map_cons, List.sum_cons]
        simp only [newFlagsNumerator]
        omega
    · cases stepped

/-- The flags of some attesters, each named once, set in turn. -/
theorem foldlM_addAttesterFlags {total : Gwei} {earned : List UInt64} :
    -- The statement holds for each list of attesters, participation, numerator and result.
    ∀ {attesters : List ValidatorIndex} {participation : EpochParticipation preset fork}
      {numerator : Gwei} {result : EpochParticipation preset fork × Gwei},
      -- Each attester is named once.
      (attesters.map UInt64.toNat).Nodup →
      -- Setting the flags of the attesters in turn gives `result`.
      attesters.foldlM (addAttesterFlags state total earned) (participation, numerator) =
        .ok result →
      -- The flags of the other validators stay.
      (∀ i, (∀ attester ∈ attesters, attester.toNat ≠ i) →
        result.1.data[i]? = participation.data[i]?) ∧
      -- Each attester has a share: its flags before the attestation and a base reward.
      ∃ shares : List (ValidatorIndex × ParticipationFlags × Gwei),
        -- The shares name the attesters, in order.
        shares.map (·.1) = attesters ∧
        -- The flags of each share are those of its attester before the attestation.
        (∀ share ∈ shares, participation.data[share.1.toNat]? = some share.2.1 ∧
          -- If the attester earns a flag it lacks, its base reward is the one of the share.
          ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, flag.val.toUInt64 ∈ earned →
            hasFlag share.2.1 flag.val.toUInt64 = false →
              getBaseReward state total share.1 = .ok share.2.2) ∧
        -- The numerator gains, for each share, the weighted base reward of each new flag.
        result.2.toNat = numerator.toNat +
          (shares.map fun share => newFlagsNumerator earned share.2.1 share.2.2).sum := by
  intro attesters participation numerator result distinct computed
  obtain ⟨kept, shares, named, facts, -, sum⟩ := foldlM_addAttesterFlags_full distinct computed
  exact ⟨kept, shares, named, facts, sum⟩

/-- After the flags of some attesters are set in turn, each attester holds its old flags. -/
theorem foldlM_addAttesterFlags_hasFlag {total : Gwei} {earned : List UInt64}
    {attesters : List ValidatorIndex} {participation : EpochParticipation preset fork}
    {numerator : Gwei} {result : EpochParticipation preset fork × Gwei}
    -- Each attester is named once.
    (distinct : (attesters.map UInt64.toNat).Nodup)
    -- Setting the flags of the attesters in turn gives `result`.
    (computed : attesters.foldlM (addAttesterFlags state total earned) (participation, numerator) =
      .ok result) :
    -- Each attester has the flags `old` before.
    ∀ attester ∈ attesters, ∃ old new, participation.data[attester.toNat]? = some old ∧
      -- It has the flags `new` after.
      result.1.data[attester.toNat]? = some new ∧
      -- It holds a flag after exactly when it held it before or the attestation earns it.
      ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, hasFlag new flag.val.toUInt64 =
        (hasFlag old flag.val.toUInt64 || decide (flag.val.toUInt64 ∈ earned)) := by
  intro attester member
  obtain ⟨-, shares, named, facts, written, -⟩ := foldlM_addAttesterFlags_full distinct computed
  rw [← named] at member
  obtain ⟨share, chosen, rfl⟩ := List.mem_map.mp member
  obtain ⟨new, found, set⟩ := written share chosen
  exact ⟨share.2.1, new, (facts share chosen).1, found, set⟩

/-- The attesters of an attestation name each validator once. -/
theorem getAttestingIndices_nodup {attestation : Attestation preset fork}
    {attesters : List ValidatorIndex}
    (computed : getAttestingIndices state attestation = .ok attesters) :
    (attesters.map UInt64.toNat).Nodup :=
  List.pairwise_map.mpr ((getAttestingIndices_sorted computed).imp fun less same =>
    UInt64.ne_of_lt less (UInt64.toNat_inj.mp same))

/-- The balances after an attestation, from Altair, at every fork. -/
theorem processAttestationAltair_balance {config : Config} {checks : SignatureChecks}
    {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {parentSlot : Slot}
    -- The attestation step takes `state` to `after`.
    (computed : processAttestationAltair config checks state attestation altair parentSlot =
      .ok after) :
    -- Some earned flags, total active balance, attesters and proposer describe the step.
    ∃ earned total attesters proposer,
      -- The attestation earns the flags `earned`, read at its inclusion delay.
      getAttestationParticipationFlagIndices state
        attestation.data (state.slot - attestation.data.slot) parentSlot = .ok earned ∧
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- From Electra, `attesters` may span several committees (EIP-7549, consensus layer).
      getAttestingIndices state attestation = .ok attesters ∧
      -- The proposer of the slot is `proposer`.
      getBeaconProposerIndex state = .ok proposer ∧
      -- Each attester has a share: its flags before the attestation and a base reward.
      ∃ shares : List (ValidatorIndex × ParticipationFlags × Gwei),
        -- The shares name the attesters, in order.
        shares.map (·.1) = attesters ∧
        -- The flags of each share are its attester's target-epoch flags before the attestation.
        (∀ share ∈ shares, (if attestation.data.target.epoch == getCurrentEpoch state then
            state.currentEpochParticipation altair
          else state.previousEpochParticipation altair).data[share.1.toNat]? = some share.2.1 ∧
          -- If the attester earns a flag it lacks, its base reward is the one of the share.
          ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, flag.val.toUInt64 ∈ earned →
            hasFlag share.2.1 flag.val.toUInt64 = false →
              getBaseReward state total share.1 = .ok share.2.2) ∧
        -- Each balance at an index `j` of `state` has a balance `final` at `j` after the step.
        ∀ j balance, state.balances.data[j]? = some balance → ∃ final,
          after.balances.data[j]? = some final ∧
          -- The proposer earns one reward, every other balance stays, and nothing overflows.
          final.toNat = balance.toNat + if proposer.toNat = j then
            -- The reward sums the weighted base reward of each earned flag that a share lacked.
            (shares.map fun share => newFlagsNumerator earned share.2.1 share.2.2).sum /
              -- The sum is divided by `(64 - 8) * 64 / 8 = 448`, rounding down.
              --
              -- Weights: Altair beacon chain specification, §Constants, Incentivization weights.
              ((WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) * WEIGHT_DENOMINATOR.toNat /
                PROPOSER_WEIGHT.toNat)
          else 0 := by
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  obtain ⟨-, shares, named, facts, sum⟩ :=
    foldlM_addAttesterFlags (getAttestingIndices_nodup run.attestersOk) run.foldedOk
  refine ⟨run.earned, run.total, run.attesters, run.proposer, run.earnedOk, run.totalOk,
    run.attestersOk, run.proposerOk, shares, named, facts, fun j balance found => ?_⟩
  -- Writing the flags keeps the balances, and from Gloas so does weighing the payment.
  --
  -- From Gloas an attestation weighs a builder payment, as [EIP-7732] specifies.
  --
  -- Neither that nor the committees of Electra change how the rewards are computed.
  --
  -- [EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
  have balances : run.result.balances = run.raised.balances := by
    rw [run.result_writes]
  have written : (setEpochParticipation state
      (attestation.data.target.epoch == getCurrentEpoch state) run.updated).balances.data[j]? =
      some balance := by
    rw [setEpochParticipation_eq]
    exact found
  obtain ⟨final, finalFound, finalValue⟩ := balance_increaseBalance run.raisedOk written
  refine ⟨final, balances ▸ finalFound, ?_⟩
  rw [finalValue, UInt64.toNat_div, sum]
  have denominator : ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
      PROPOSER_WEIGHT).toNat = (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) *
        WEIGHT_DENOMINATOR.toNat / PROPOSER_WEIGHT.toNat := by decide
  rw [denominator]
  simp

end EthLib.Consensus
